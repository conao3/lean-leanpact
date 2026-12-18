import SchemaFits.Json

/-!
Source-level diagnostics. This is presentation code, *not* a verdict procedure.
It is called only after the complete, round-tripped witness passed the checker.
Unresolved/localization-unsafe constructs get a non-precise fallback, never a
guessed location.
-/

open Lean

namespace SchemaFits.Explain

structure Detail where
  schemaPointer : Option String
  instancePointer : Option String
  keyword : Option String
  reason : String
  expected : Json
  actual : Json
  precise : Bool := true

def Detail.toJson (d : Detail) : Json := Json.mkObj [
  ("oldAccepted", .bool true), ("newAccepted", .bool false),
  ("schemaPointer", Lean.toJson d.schemaPointer), ("instancePointer", Lean.toJson d.instancePointer),
  ("keyword", Lean.toJson d.keyword), ("reason", .str d.reason),
  ("expected", d.expected), ("actual", d.actual), ("precise", .bool d.precise)]

private def get (j : Json) (k : String) := (j.getObjVal? k).toOption
private def ptr (s k : String) := s ++ "/" ++ JsonFront.escapeToken k
private def arr (j : Json) := j.getArr?.toOption.getD #[]
private def obj (j : Json) := (j.getObj?.toOption.map (·.toList)).getD []
private def nat (n : Nat) : Json := toJson n
private def report (sp ip kw reason : String) (expected actual : Json) : Detail :=
  ⟨some (ptr sp kw), some ip, some kw, reason, expected, actual, true⟩

private def matchesType (x : Json) : String → Bool
  | "null" => x == Json.null
  | "boolean" => x.getBool?.isOk
  | "integer" => (x.getNum?.toOption.bind JsonFront.ratOfJsonNumber?).any (fun q => q.den == 1)
  | "number" => x.getNum?.isOk
  | "string" => x.getStr?.isOk
  | "array" => x.getArr?.isOk
  | "object" => x.getObj?.isOk
  | _ => false

/-- Check a context-independent atomic keyword with the *same* frontend and
verified validator, rather than replicating numeric, Unicode or regex semantics. -/
private def rejectsAtom (kw : String) (limit x : Json) : Bool :=
  match JsonFront.parseSchema (Json.mkObj [(kw, limit)]), JsonFront.toJVal 512 x with
  | .ok (s, u), .ok v => u.isEmpty && !validate s v
  | _, _ => false

private def atomic : List (String × String) := [
  ("minimum", "number is below the inclusive minimum"),
  ("maximum", "number exceeds the inclusive maximum"),
  ("exclusiveMinimum", "number is not above the exclusive minimum"),
  ("exclusiveMaximum", "number is not below the exclusive maximum"),
  ("multipleOf", "number is not a multiple of the required divisor"),
  ("minLength", "string is too short"), ("maxLength", "string is too long"),
  ("pattern", "string does not match the required pattern"),
  ("const", "value differs from the required constant"), ("enum", "value is not an allowed choice"),
  ("minItems", "array has too few items"), ("maxItems", "array has too many items"),
  ("minProperties", "object has too few properties"), ("maxProperties", "object has too many properties"),
  ("uniqueItems", "array contains repeated values")]

/-- Find the first independently justified failure at a source or instance location.
Do not descend through disjunction or negation on mere branch failure. -/
private def locate : Nat → Json → Json → Json → String → String → Option Detail
  | 0, _, _, _, _, _ => none
  | depth + 1, old, schema, x, sp, ip => Id.run do
    if schema == Json.bool false then
      return some ⟨some sp, some ip, none, "the new schema forbids this value", .bool false, x, true⟩
    if let some ts := get schema "type" then
      let names := ts.getStr?.toOption.toList ++ (arr ts).toList.filterMap (·.getStr?.toOption)
      if !names.any (matchesType x) then
        return some (report sp ip "type" "value has the wrong JSON type" ts x)
    for (kw, why) in atomic do
      if let some v := get schema kw then
        if rejectsAtom kw v x then
          let actual := match kw with
            | "minLength" | "maxLength" => nat (x.getStr?.toOption.getD "").length
            | "minItems" | "maxItems" => nat (arr x).size
            | "minProperties" | "maxProperties" => nat (obj x).length
            | _ => x
          return some (report sp ip kw why v actual)
    if x.getObj?.isOk then
      let required := arr ((get schema "required").getD Json.null)
      for req in required do
        if let .str k := req then
          if (get x k).isNone then
            return some (report sp ip "required" s!"required property '{k}' is missing" req (toJson ((obj x).map Prod.fst)))
      let oldProps := (get old "properties").getD Json.null
      let props := (get schema "properties").getD Json.null
      for (k, value) in obj x do
        if let some sub := get props k then
          if let some d := locate depth ((get oldProps k).getD Json.null) sub value
              (ptr (ptr sp "properties") k) (ptr ip k) then
            if old.getObj?.isOk && (get oldProps k).isNone && !required.contains (.str k) then
              return some { d with reason := s!"optional property '{k}' is constrained when present: {d.reason}" }
            return some d
        let patterns := obj ((get schema "patternProperties").getD Json.null)
        let matching := patterns.filter fun (pat, _) =>
          (Regex.parseEcma? pat).any (fun rx => rx.matchesB k)
        for (pat, sub) in matching do
          if let some d := locate depth Json.null sub value (ptr (ptr sp "patternProperties") pat) (ptr ip k) then
            return some d
        if (get props k).isNone && matching.isEmpty then
          if let some sub := get schema "additionalProperties" then
            if sub == Json.bool false then
              return some (report sp (ptr ip k) "additionalProperties" s!"additional property '{k}' is not allowed" sub value)
            if let some d := locate depth Json.null sub value (ptr sp "additionalProperties") (ptr ip k) then
              return some d
    if let .arr xs := x then
      let prefs := arr ((get schema "prefixItems").getD Json.null)
      let oldPrefs := arr ((get old "prefixItems").getD Json.null)
      for (v, i) in xs.toList.zipIdx do
        let oi := (oldPrefs[i]?.orElse fun _ => get old "items").getD Json.null
        if let some si := prefs[i]? then
          if let some d := locate depth oi si v (ptr (ptr sp "prefixItems") (toString i)) (ptr ip (toString i)) then
            return some d
        else if let some si := get schema "items" then
          if let some d := locate depth oi si v (ptr sp "items") (ptr ip (toString i)) then
            return some d
    for (sub, i) in (arr ((get schema "allOf").getD Json.null)).toList.zipIdx do
      if let some d := locate depth Json.null sub x (ptr (ptr sp "allOf") (toString i)) ip then
        return some d
    return none

/-- A precise reason is optional. The acceptance flags are for the complete
documents, not the isolated keyword, and do not depend on localization. -/
def explain (old new witness : Json) : Detail :=
  (locate 64 old new witness "" "").getD
    ⟨none, none, none, "the new schema rejects this instance; the exact constraint was not localized",
      .bool true, witness, false⟩

end SchemaFits.Explain
