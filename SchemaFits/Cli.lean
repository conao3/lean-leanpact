import SchemaFits.Json

/-!
# Command-line driver logic

Pure functions shared by the `schemafits` executable and the test driver.
-/

open Lean

namespace SchemaFits.Cli

/-- The outcome of `schemafits check`. -/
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
  message : String

/-- The maximum JSON nesting depth accepted. -/
def maxDepth : Nat := 512

/-- Parse an offline URI-to-schema registry JSON object (`{ "https://...": <schema>, ... }`).
Guards extreme numeric exponents and excessive JSON nesting depth before/after
`Json.parse`, reporting resource limits via the unsupported array (exit 2) while
malformed JSON or non-object registries remain errors (exit 3). -/
def parseRegistry (text : String) : Except String (List (String × Json) × Array String) := do
  match JsonFront.sanitizeExtremeExponents text with
  | some sanitized =>
    match Json.parse sanitized with
    | .ok (.obj _) =>
      pure ([], #[s!"registry: # (number exponent exceeds limit {JsonFront.maxDecimalExponent})"])
    | .ok _ => throw "registry: expected a JSON object mapping URIs to schemas"
    | .error e => throw s!"registry: invalid JSON: {e}"
  | none =>
    let j ← match Json.parse text with
      | .ok j => pure j
      | .error e => throw s!"registry: invalid JSON: {e}"
    if JsonFront.jsonDepthExceeded maxDepth j then
      pure ([], #[s!"registry: # (JSON nesting depth exceeds limit {maxDepth})"])
    else
      match j with
      | .obj kvs => pure (kvs.toList, #[])
      | _ => throw "registry: expected a JSON object mapping URIs to schemas"

/-- Parse one schema document with an optional offline URI-to-schema registry
and optional instance-depth specialization. Resource limits (extreme numeric
exponents and excessive JSON nesting depth) are reported as `unknown` (via the
unsupported list) rather than malformed-input errors, while syntactically
invalid JSON or invalid schemas remain errors. -/
def loadSchemaWith (label text : String) (registry : List (String × Json) := [])
    (instanceDepth? : Option Nat := none) : Except String (Schema × Array String) := do
  -- Guard extreme numeric exponents (both positive like `1e10001` and negative
  -- like `1e-10001`) BEFORE `Json.parse` allocates huge integers.
  match JsonFront.sanitizeExtremeExponents text with
  | some sanitized =>
    match Json.parse sanitized with
    | .ok _ =>
      pure (Schema.top, #[s!"# (number exponent exceeds limit {JsonFront.maxDecimalExponent})"])
    | .error e => throw s!"{label}: invalid JSON: {e}"
  | none =>
    let j ← match Json.parse text with
      | .ok j => pure j
      | .error e => throw s!"{label}: invalid JSON: {e}"
    if JsonFront.jsonDepthExceeded maxDepth j then
      pure (Schema.top, #[s!"# (JSON nesting depth exceeds limit {maxDepth})"])
    else
      match JsonFront.parseSchemaWith j registry instanceDepth? with
      | .ok r => pure r
      | .error e => throw s!"{label}: invalid schema: {e}"

/-- Parse one standalone schema document (no external registry, no depth specialization). -/
def loadSchema (label text : String) : Except String (Schema × Array String) :=
  loadSchemaWith label text [] none

/-- Parse one JSON instance document for direct `validate` execution. -/
def loadInstance (label text : String) : Except String (JVal × Array String) := do
  match JsonFront.sanitizeExtremeExponents text with
  | some sanitized =>
    match Json.parse sanitized with
    | .ok _ =>
      pure (.null, #[s!"# (number exponent exceeds limit {JsonFront.maxDecimalExponent})"])
    | .error e => throw s!"{label}: invalid JSON: {e}"
  | none =>
    let j ← match Json.parse text with
      | .ok j => pure j
      | .error e => throw s!"{label}: invalid JSON: {e}"
    if JsonFront.jsonDepthExceeded maxDepth j then
      pure (.null, #[s!"# (JSON nesting depth exceeds limit {maxDepth})"])
    else
      match (JsonFront.parseJValP "#" j).run {} with
      | .ok (v, st) => pure (v, st.unsupported)
      | .error e => throw s!"{label}: invalid instance: {e}"

/-- Directly translate `schemaText` and `instanceText` (using an explicit offline
registry when supplied, and specializing productive recursive `$ref`/`$dynamicRef`
at `v.depth` for exact validation) and run the verified executable validator
`SchemaFits.validate` (bypassing `subsumes` and `check`).
Returns `.compatible` (exit 0) when valid, `.incompatible` (exit 1) when
invalid, `.unknown` (exit 2) when unsupported, and `.error` (exit 3) on syntax
or schema errors. -/
def runValidateWith (registry : List (String × Json)) (schemaText instanceText : String) : Outcome :=
  match loadInstance "instance" instanceText with
  | .error e => { status := .error, message := e }
  | .ok (v, ui) =>
    if !ui.isEmpty then
      { status := .unknown, unsupportedOld := ui,
        message := "instance uses features outside the supported subset" }
    else
      match loadSchemaWith "schema" schemaText registry (some v.depth) with
      | .error e => { status := .error, message := e }
      | .ok (s, us) =>
        if !us.isEmpty then
          { status := .unknown, unsupportedNew := us,
            message := "schema uses features outside the supported subset" }
        else if validate s v then
          { status := .compatible, message := "instance is valid under the schema" }
        else
          { status := .incompatible, message := "instance is invalid under the schema" }

/-- Standalone direct validation (empty registry). -/
def runValidate (schemaText instanceText : String) : Outcome :=
  runValidateWith [] schemaText instanceText

/-- Run the compatibility check on two schema documents with an explicit offline
registry. Productive recursive references in `new` are specialized ONLY when
`old` is proved finite (`finiteCandidates? old = some vs`), at `max_{v ∈ vs} v.depth`,
which is exact on every instance accepted by `old`; general (non-finite) sources
never use bounded unfolding and return `unknown` on recursive cycles. -/
def runCheckWith (registry : List (String × Json)) (oldText newText : String) : Outcome :=
  match loadSchemaWith "old" oldText registry none with
  | .error e => { status := .error, message := e }
  | .ok (old, uo) =>
    let newDepth? : Option Nat :=
      if uo.isEmpty then
        (finiteCandidates? old).map fun vs =>
          vs.foldl (fun acc v => max acc v.depth) 0
      else none
    match loadSchemaWith "new" newText registry newDepth? with
    | .error e => { status := .error, message := e }
    | .ok (new, un) =>
      if !uo.isEmpty || !un.isEmpty then
        { status := .unknown, unsupportedOld := uo, unsupportedNew := un,
          message := "a schema uses keywords outside the supported subset" }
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
                { status := .incompatible, counterexample := some j,
                  message := "the old schema accepts this instance but the new schema rejects it" }
              else
                { status := .unknown,
                  message := "a counterexample failed round-trip serialization verification" }
            | .error _ =>
              { status := .unknown,
                message := "a counterexample could not be re-parsed after serialization" }
          | none =>
            { status := .unknown, message := "a counterexample was found but cannot be printed" }
        | .unknown =>
          { status := .unknown,
            message := "neither compatibility nor a counterexample could be established" }

/-- Run the compatibility check on two standalone schema documents (empty registry). -/
def runCheck (oldText newText : String) : Outcome :=
  runCheckWith [] oldText newText

/-- Machine-readable output. -/
def Outcome.toJson (o : Outcome) : Json :=
  Json.mkObj <|
    [("result", Json.str o.status.name), ("message", Json.str o.message)] ++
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
  let uns := (o.unsupportedOld.toList.map (fun p => s!"\nunsupported in old: {p}")) ++
    (o.unsupportedNew.toList.map (fun p => s!"\nunsupported in new: {p}"))
  head ++ cex ++ String.join uns

end SchemaFits.Cli
