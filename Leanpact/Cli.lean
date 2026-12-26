import Leanpact.Explain
import Leanpact.Recursive
import Leanpact.Yaml

/-!
# Command-line driver logic

Pure functions shared by the `leanpact` executable and the test driver.
-/

open Lean

namespace Leanpact.Cli

/-- The outcome of `leanpact check`. -/
inductive Status where
  | compatible
  | incompatible
  | unknown
  | error
  deriving DecidableEq, Repr

/-- The process exit code for a status. -/
def Status.exitCode : Status → UInt32
  | .compatible => 0
  | .incompatible => 1
  | .unknown => 2
  | .error => 3

/-- The name of a status in output. -/
def Status.name : Status → String
  | .compatible => "compatible"
  | .incompatible => "incompatible"
  | .unknown => "unknown"
  | .error => "error"

/-- Everything the CLI reports. -/
structure Outcome where
  status : Status
  counterexample : Option Json := none
  unsupportedOld : Array String := #[]
  unsupportedNew : Array String := #[]
  /-- What `unsupportedOld` and `unsupportedNew` describe in text output. The JSON
  report always uses the keys `old` and `new`. -/
  oldLabel : String := "old"
  newLabel : String := "new"
  message : String
  diagnostic : Option Explain.Detail := none
  minimumCost : Option Nat := none
  reasonCode : Option String := none

/-- The maximum JSON nesting depth accepted. -/
def maxDepth : Nat := 512

/-- Parse JSON text whose nesting depth is already bounded by `maxDepth`. Every
object must have distinct keys, because `Json.parse` keeps only the last value. -/
private def parseJson (text : String) : Except String Json := do
  let j ← (Json.parse text).mapError (s!"invalid JSON: {·}")
  match Yaml.checkJsonKeys text maxDepth with
  | .ok () => pure j
  | .error (.depthLimit e) | .error (.invalid e) => throw s!"invalid JSON: {e}"

/-- Parse an offline URI-to-schema registry JSON object (`{ "https://...": <schema>, ... }`).
Guards extreme numeric exponents and excessive JSON nesting depth before/after
`Json.parse`, reporting resource limits via the unsupported array (exit 2) while
malformed JSON or non-object registries remain errors (exit 3). -/
def parseRegistry (text : String) : Except String (List (String × Json) × Array String) := do
  if JsonFront.rawJsonDepthExceeded maxDepth text then
    pure ([], #[s!"registry: # (JSON nesting depth exceeds limit {maxDepth})"])
  else
    match JsonFront.sanitizeExtremeExponents text with
    | some sanitized =>
      match parseJson sanitized with
      | .ok (.obj kvs) =>
        if let .error e := JsonFront.normalizeRegistry kvs.toList then
          throw s!"registry: {e}"
        pure ([], #[s!"registry: # (number exponent exceeds limit {JsonFront.maxDecimalExponent})"])
      | .ok _ => throw "registry: expected a JSON object mapping URIs to schemas"
      | .error e => throw s!"registry: {e}"
    | none =>
      let j ← (parseJson text).mapError (s!"registry: {·}")
      if JsonFront.jsonDepthExceeded maxDepth j then
        pure ([], #[s!"registry: # (JSON nesting depth exceeds limit {maxDepth})"])
      else
        match j with
        | .obj kvs =>
          match JsonFront.normalizeRegistry kvs.toList with
          | .ok norm => pure (norm, #[])
          | .error e => throw s!"registry: {e}"
        | _ => throw "registry: expected a JSON object mapping URIs to schemas"

private def loadSchemaReport (label text : String) (registry : List (String × Json) := [])
    (instanceDepth? : Option Nat := none) : Except String (Schema × JsonFront.SchemaReport) := do
  if JsonFront.rawJsonDepthExceeded maxDepth text then
    pure (Schema.top, { unsupported := #[s!"# (JSON nesting depth exceeds limit {maxDepth})"], causes := #[.limit] })
  else
    -- Guard extreme numeric exponents (both positive like `1e10001` and negative
    -- like `1e-10001`) BEFORE `Json.parse` allocates huge integers.
    match JsonFront.sanitizeExtremeExponents text with
    | some sanitized =>
      match parseJson sanitized with
      | .ok _ =>
        pure (Schema.top, { unsupported := #[s!"# (number exponent exceeds limit {JsonFront.maxDecimalExponent})"], causes := #[.limit] })
      | .error e => throw s!"{label}: {e}"
    | none =>
      let j ← (parseJson text).mapError (s!"{label}: {·}")
      if JsonFront.jsonDepthExceeded maxDepth j then
        pure (Schema.top, { unsupported := #[s!"# (JSON nesting depth exceeds limit {maxDepth})"], causes := #[.limit] })
      else
        match JsonFront.parseSchemaReport j registry instanceDepth? with
        | .ok r => pure r
        | .error e => throw s!"{label}: invalid schema: {e}"

/-- Parse one schema document with an optional offline URI-to-schema registry
and optional instance-depth specialization. Resource limits (extreme numeric
exponents and excessive JSON nesting depth) are reported as `unknown` (via the
unsupported list) rather than malformed-input errors, while syntactically
invalid JSON, duplicate object keys or invalid schemas are errors. -/
def loadSchemaWith (label text : String) (registry : List (String × Json) := [])
    (instanceDepth? : Option Nat := none) : Except String (Schema × Array String) := do
  let (schema, report) ← loadSchemaReport label text registry instanceDepth?
  pure (schema, report.unsupported)

private def unknownCode (causes : Array JsonFront.UnsupportedCause) : String :=
  if causes.any (fun c => c == .reference || c == .cycle) then "reference"
  else if causes.contains .limit then "resource-limit"
  else "unsupported-keyword"

/-- Parse one standalone schema document (no external registry, no depth specialization). -/
def loadSchema (label text : String) : Except String (Schema × Array String) :=
  loadSchemaWith label text [] none

/-- Parse one JSON instance document for direct `validate` execution. -/
def loadInstance (label text : String) : Except String (JVal × Array String) := do
  if JsonFront.rawJsonDepthExceeded maxDepth text then
    pure (.null, #[s!"# (JSON nesting depth exceeds limit {maxDepth})"])
  else
    match JsonFront.sanitizeExtremeExponents text with
    | some sanitized =>
      match parseJson sanitized with
      | .ok _ =>
        pure (.null, #[s!"# (number exponent exceeds limit {JsonFront.maxDecimalExponent})"])
      | .error e => throw s!"{label}: {e}"
    | none =>
      let j ← (parseJson text).mapError (s!"{label}: {·}")
      if JsonFront.jsonDepthExceeded maxDepth j then
        pure (.null, #[s!"# (JSON nesting depth exceeds limit {maxDepth})"])
      else
        match (JsonFront.parseJValP "#" j).run {} with
        | .ok (v, st) => pure (v, st.unsupported)
        | .error e => throw s!"{label}: invalid instance: {e}"

/-- Directly translate `schemaText` and `instanceText` (using an explicit offline
registry when supplied, and specializing productive recursive `$ref`/`$dynamicRef`
at `v.depth` for exact validation) and run the verified executable validator
`Leanpact.validate` (bypassing `subsumes` and `check`).
Returns `.compatible` (exit 0) when valid, `.incompatible` (exit 1) when
invalid, `.unknown` (exit 2) when unsupported, and `.error` (exit 3) on syntax
or schema errors. -/
def runValidateWith (registry : List (String × Json)) (schemaText instanceText : String) : Outcome :=
  match loadInstance "instance" instanceText with
  | .error e => { status := .error, message := e }
  | .ok (v, ui) =>
    if !ui.isEmpty then
      { status := .unknown, unsupportedOld := ui, oldLabel := "instance", reasonCode := some "resource-limit",
        message := "instance uses features outside the supported subset" }
    else
      match loadSchemaReport "schema" schemaText registry (some v.depth) with
      | .error e => { status := .error, message := e }
      | .ok (s, us) =>
        if !us.unsupported.isEmpty then
          { status := .unknown, unsupportedNew := us.unsupported, reasonCode := some (unknownCode us.causes),
            newLabel := "schema",
            message := "schema uses features outside the supported subset" }
        else if validate s v then
          { status := .compatible, message := "instance is valid under the schema" }
        else
          { status := .incompatible, message := "instance is invalid under the schema" }

/-- Standalone direct validation (empty registry). -/
def runValidate (schemaText instanceText : String) : Outcome :=
  runValidateWith [] schemaText instanceText

/-- Localization is only attempted *after* full round-trip witness verification. -/
private def witnessed (oldText newText : String) (j : Json) : Outcome :=
  let d := Explain.explain ((Json.parse oldText).toOption.getD .null)
    ((Json.parse newText).toOption.getD .null) j
  { status := .incompatible, counterexample := some j, diagnostic := some d,
    message := "the old schema accepts this instance but the new schema rejects it" }

private def unsupportedResult (uo un : JsonFront.SchemaReport) : Outcome :=
  let code := unknownCode (uo.causes ++ un.causes)
  { status := .unknown, unsupportedOld := uo.unsupported, unsupportedNew := un.unsupported, reasonCode := some code,
    message := match code with
      | "reference" => "a reference could not be resolved or recursive inclusion was not established"
      | "resource-limit" => "schema translation reached a resource limit"
      | _ => "a schema uses keywords outside the supported subset" }

/-- Use a small specialization only to *propose* a finite counterexample.
The original pair is independently translated again at the exact depth of the
serialized/reparsed instance; a bounded compatible verdict is never returned. -/
private def recursiveWitness? (registry : List (String × Json)) (a b : Json) : Option Json := do
  let (sa, ua) ← (JsonFront.parseSchemaWith a registry (some 1)).toOption
  let (sb, ub) ← (JsonFront.parseSchemaWith b registry (some 1)).toOption
  guard (ua.isEmpty && ub.isEmpty)
  let .incompatible v := check sa sb | none
  let j ← JsonFront.ofJVal v
  let w ← (Json.parse j.compress >>= JsonFront.toJVal maxDepth).toOption
  let (actualOld, uo) ← (JsonFront.parseSchemaWith a registry (some w.depth)).toOption
  let (actualNew, un) ← (JsonFront.parseSchemaWith b registry (some w.depth)).toOption
  guard (uo.isEmpty && un.isEmpty && IsWitness actualOld actualNew w)
  return j

/-- Trusted CLI rule for identical, well-formed documents and strictly
guarded reference cycles under the same immutable offline registry.
The widening rule uses the parsed certificate in Recursive.parsedIncludes_sound. -/
private def recursiveOutcome? (registry : List (String × Json)) (ot nt : String)
    (uo un : JsonFront.SchemaReport) : Option Outcome := do
  -- Requiring cycles on *both* sides preserves conservative processing of
  -- an unrestricted nonrecursive source against a recursive target.
  guard (!uo.causes.isEmpty && !un.causes.isEmpty && (uo.causes ++ un.causes).all (· == .cycle))
  let old ← (Json.parse ot).toOption
  let new ← (Json.parse nt).toOption
  guard (JsonFront.guardedReferencesSupported old registry && JsonFront.guardedReferencesSupported new registry)
  if old == new then
    return { status := .compatible, message := "identical supported recursive documents under the same registry" }
  if Recursive.parsedIncludes old new then
    return { status := .compatible, message := "all local constraints widen under strictly smaller recursive children" }
  let w ← recursiveWitness? registry old new
  return witnessed ot nt w

/-- Run the compatibility check on two schema documents with an explicit offline
registry. Productive recursive references in `new` are specialized ONLY when
`old` is proved finite (`finiteCandidates? old = some vs`), at `max_{v ∈ vs} v.depth`,
which is exact on every instance accepted by `old`; general sources can be certified by recursive identity or the proven
positive-grammar inclusion rule. Bounded expansion only proposes witnesses,
which are rechecked on the originals at the exact serialized instance depth. -/
def runCheckWith (registry : List (String × Json)) (oldText newText : String) : Outcome :=
  match loadSchemaReport "old" oldText registry none with
  | .error e => { status := .error, message := e }
  | .ok (old, uo) =>
    let newDepth? : Option Nat :=
      if uo.unsupported.isEmpty then
        (finiteCandidates? old).map fun vs =>
          vs.foldl (fun acc v => max acc v.depth) 0
      else none
    match loadSchemaReport "new" newText registry newDepth? with
    | .error e => { status := .error, message := e }
    | .ok (new, un) =>
      if !uo.unsupported.isEmpty || !un.unsupported.isEmpty then
        (recursiveOutcome? registry oldText newText uo un).getD (unsupportedResult uo un)
      else
        match check old new with
        | .compatible =>
          { status := .compatible,
            message := "every instance accepted by the old schema is accepted by the new schema" }
        | .incompatible w =>
          match JsonFront.ofJVal w with
          | some j =>
            -- Re-verify the witness after JSON serialization and re-parsing.
            match Json.parse j.compress >>= JsonFront.toJVal maxDepth with
            | .ok w' =>
              if IsWitness old new w' then
                let out := witnessed oldText newText j
                if minimalWitnessB old new w' then
                  { out with minimumCost := some w'.witnessCost }
                else out
              else
                { status := .unknown,
                  reasonCode := some "witness-serialization", message := "a counterexample failed round-trip serialization verification" }
            | .error _ =>
              { status := .unknown,
                reasonCode := some "witness-serialization", message := "a counterexample could not be re-parsed after serialization" }
          | none =>
            { status := .unknown, reasonCode := some "witness-serialization", message := "a counterexample was found but cannot be printed" }
        | .unknown =>
          { status := .unknown,
            reasonCode := some "inconclusive", message := "neither compatibility nor a counterexample could be established" }

/-- The outcome when the offline registry itself exceeds a resource limit. -/
def registryLimit (unsupported : Array String) : Outcome :=
  { status := .unknown, unsupportedOld := unsupported, oldLabel := "registry", reasonCode := some "resource-limit",
    message := "registry exceeds resource limits" }

/-- Run the compatibility check on two standalone schema documents (empty registry). -/
def runCheck (oldText newText : String) : Outcome :=
  runCheckWith [] oldText newText

/-- Machine-readable output. -/
def Outcome.toJson (o : Outcome) : Json :=
  Json.mkObj <|
    [("result", Json.str o.status.name), ("message", Json.str o.message)] ++
    (o.diagnostic.toList.map (fun d => ("diagnostic", d.toJson))) ++
    (o.minimumCost.toList.map fun n => ("minimality", Json.mkObj [
      ("proven", Json.bool true), ("metric", Json.str "witnessCost"), ("cost", Lean.toJson n)])) ++
    (if o.status == .unknown then
      [("reasonCode", Json.str (o.reasonCode.getD
        (if o.unsupportedOld.isEmpty && o.unsupportedNew.isEmpty then "inconclusive"
         else "unsupported-keyword")))]
     else []) ++
    (match o.counterexample with
     | some j => [("counterexample", j)]
     | none => []) ++
    (if o.unsupportedOld.isEmpty && o.unsupportedNew.isEmpty then []
     else [("unsupported", Json.mkObj [
       ("old", Json.arr (o.unsupportedOld.map Json.str)),
       ("new", Json.arr (o.unsupportedNew.map Json.str))])])

/-- Human-readable output. -/
def Outcome.toText (o : Outcome) : String :=
  let head := s!"{o.status.name}: {o.message}"
  let cex := match o.counterexample with
    | some j => s!"\ncounterexample: {j.compress}"
    | none => ""
  let list (label : String) (items : Array String) :=
    items.toList.map fun p => s!"\nunsupported in {label}: {p.dropPrefix (label ++ ": ")}"
  let uns := list o.oldLabel o.unsupportedOld ++ list o.newLabel o.unsupportedNew
  let diag := match o.diagnostic with
    | none => ""
    | some d =>
      let loc := match d.schemaPointer, d.instancePointer with
        | some s, some i => s!" (new #{s}, instance #{i})"
        | _, _ => ""
      let values := if d.precise then s!"; expected: {d.expected.compress}; actual: {d.actual.compress}" else ""
      s!"\nreason: {d.reason}{loc}{values}"
  let minimum := (o.minimumCost.map fun n =>
    s!"\nminimum: proved globally minimal under witnessCost (cost {n})").getD ""
  head ++ cex ++ diag ++ minimum ++ String.join uns

end Leanpact.Cli
