import Leanpact.Cli
import Leanpact.Compare

/-! Compare both directions, preserving the evidence for each independent check. -/

open Lean
namespace Leanpact.Cli

structure DiffReport where
  forward : Outcome
  reverse : Outcome
  /-- The reason when a failure before the comparison applies to both directions. -/
  message? : Option String := none

/-- Report a failure that prevented both directions from being checked. -/
def DiffReport.ofOutcome (o : Outcome) : DiffReport :=
  { forward := o, reverse := o, message? := some o.message }

private def decision : Status → Option Bool
  | .compatible => some true
  | .incompatible => some false
  | _ => none

def DiffReport.change (r : DiffReport) : Change :=
  classifyChange (decision r.forward.status) (decision r.reverse.status)

/-- Equality is the CI gate for diff. One verified separator suffices to fail it. -/
def DiffReport.status (r : DiffReport) : Status :=
  if r.forward.status == .error || r.reverse.status == .error then .error
  else match r.change with
    | .equivalent => .compatible
    | .unknown => .unknown
    | _ => .incompatible

private def DiffReport.summary (r : DiffReport) : String × String :=
  if r.status == .error then ("error", "a document could not be checked")
  else match r.change with
    | .equivalent => ("equivalent", "both schemas accept exactly the same instances")
    | .widened => ("widened", "all old values still fit, and the new schema accepts more")
    | .narrowed => ("narrowed", "the new schema rejects some old values and accepts no new ones")
    | .incomparable => ("incomparable", "each schema accepts a value the other rejects")
    | .different => ("different", "a counterexample proves a change, but one direction remains open")
    | .unknown => ("unknown", "neither equivalence nor a difference was established")

def DiffReport.toJson (r : DiffReport) : Json :=
  Json.mkObj [("result", .str r.status.name), ("change", .str r.summary.1),
    ("message", .str (r.message?.getD r.summary.2)), ("forward", r.forward.toJson), ("reverse", r.reverse.toJson)]

def DiffReport.toText (r : DiffReport) : String :=
  let detail (label : String) (o : Outcome) :=
    let witness := o.counterexample.map (fun j => s!"\n  counterexample: {j.compress}")
    let reason := o.diagnostic.map (fun d => s!"\n  {d.reason}" ++
      ((d.schemaPointer.map fun p => s!" (rejecting schema #{p})").getD ""))
    let minimum := o.minimumCost.map fun n => s!"\n  minimum witnessCost: {n}"
    let verdict := if o.status == .unknown || o.status == .error then o.toText else o.status.name
    s!"{label}: {verdict}" ++ witness.getD "" ++ reason.getD "" ++ minimum.getD ""
  s!"{r.summary.1}: {r.summary.2}\n" ++ detail "old → new" r.forward ++
    "\n" ++ detail "new → old" r.reverse

/-- Resolve and validate each direction independently. A finite source can
specialize recursive references, so blindly swapping intermediate trees is unsafe. -/
def runDiffWith (registry : List (String × Json)) (oldText newText : String) : DiffReport :=
  { forward := runCheckWith registry oldText newText
    reverse := runCheckWith registry newText oldText }

end Leanpact.Cli
