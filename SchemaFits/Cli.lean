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

/-- Parse one schema document. Resource limits (extreme numeric exponents and
excessive JSON nesting depth) are reported as `unknown` (via the unsupported
list) rather than malformed-input errors, while syntactically invalid JSON or
invalid schemas remain errors. -/
def loadSchema (label text : String) : Except String (Schema × Array String) := do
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
      match JsonFront.parseSchema j with
      | .ok r => pure r
      | .error e => throw s!"{label}: invalid schema: {e}"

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

/-- Directly translate `schemaText` and `instanceText` and run the verified
executable validator `SchemaFits.validate` (bypassing `subsumes` and `check`).
Returns `.compatible` (exit 0) when valid, `.incompatible` (exit 1) when
invalid, `.unknown` (exit 2) when unsupported, and `.error` (exit 3) on syntax
or schema errors. -/
def runValidate (schemaText instanceText : String) : Outcome :=
  match loadSchema "schema" schemaText, loadInstance "instance" instanceText with
  | .error e, _ => { status := .error, message := e }
  | _, .error e => { status := .error, message := e }
  | .ok (s, us), .ok (v, ui) =>
    if !us.isEmpty || !ui.isEmpty then
      { status := .unknown, unsupportedOld := ui, unsupportedNew := us,
        message := "schema or instance uses features outside the supported subset" }
    else if validate s v then
      { status := .compatible, message := "instance is valid under the schema" }
    else
      { status := .incompatible, message := "instance is invalid under the schema" }

/-- Run the check on two schema documents given as text. -/
def runCheck (oldText newText : String) : Outcome :=
  match loadSchema "old" oldText, loadSchema "new" newText with
  | .error e, _ => { status := .error, message := e }
  | _, .error e => { status := .error, message := e }
  | .ok (old, uo), .ok (new, un) =>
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
