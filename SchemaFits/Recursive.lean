import SchemaFits.Json

/-!
# Positive self-recursive object schemas

Trusted boundary: `parse?` recognizes a closed grammar. A direct member equal to
{"$ref":"#"} recurses on that member's value. Everything else is translated by
the usual frontend, after rejecting reference-bearing, scope-changing, or
unknown syntax. This excludes ref paths with hidden resource or annotation
dependencies. Unrecognized documents produce no certificate.

`AcceptsTree` is an inductive specification on finite JSON values. Its local
schema checks the entire ordinary object, including required fields and the
presence of named child fields in additionalProperties. Recursive members impose
the same tree predicate on a strictly smaller value. No unfolding depth, test
result, or translation of an unsupported keyword is used to infer inclusion.
-/

open Lean

namespace SchemaFits.Recursive

structure Tree where
  localSchema : Schema
  children : List String

/-- A finite derivation of the recursive constraints on an ordinary JSON instance.
No premises for absent optional children. -/
inductive AcceptsTree (t : Tree) : JVal → Prop where
  | node (v : JVal) (localOk : Accepts t.localSchema v)
      (childrenOk : ∀ (m : List (String × JVal)), v = .obj m →
        ∀ (k : String) (x : JVal), (k,x) ∈ m → k ∈ t.children → AcceptsTree t x) :
      AcceptsTree t v

/-- Direction is old to new. Only equal recursive member sets are certified;
all non-recursive constraints use the existing proven inclusion checker. -/
def includes (old new : Tree) : Bool :=
  old.children == new.children && subsumes old.localSchema new.localSchema

/-- A certificate checks *all* finite instances, by induction on their
acceptance derivations (with an induction hypothesis for each real child). -/
theorem includes_sound {old new : Tree} (cert : includes old new = true) :
    ∀ {v}, AcceptsTree old v → AcceptsTree new v := by
  simp only [includes, Bool.and_eq_true, beq_iff_eq] at cert
  obtain ⟨keys, hlocal⟩ := cert
  intro v hv
  induction hv with
  | node v ha ch ih =>
    apply AcceptsTree.node v (subsumes_sound hlocal v ha)
    intro m hm k x hx hk
    exact ih m hm k x hx (keys ▸ hk)

private def simpleLeaf (j : Json) : Bool := Id.run do
  if j.getBool?.isOk then return true
  let .ok o := j.getObj? | return false
  return o.toList.all fun (k,_) => ["type", "minimum", "exclusiveMinimum",
    "maximum", "exclusiveMaximum", "multipleOf", "minLength", "maxLength", "pattern",
    "const", "enum", "minItems", "maxItems", "minProperties", "maxProperties",
    "uniqueItems"].contains k

/-- Parse this small recursive grammar exactly; neither arbitrary recursively
nested documents nor negative occurrences of the self reference are accepted. -/
def parse? (doc : Json) : Option Tree := do
  let root ← doc.getObj?.toOption
  guard (root.toList.all fun (k,_) =>
    ["type","properties","required","additionalProperties","minProperties","maxProperties","$schema"].contains k)
  guard (root.get? "type" == some (.str "object"))
  if let some a := root.get? "additionalProperties" then guard (simpleLeaf a)
  let props ← (← root.get? "properties").getObj?.toOption
  let selfRef := Json.mkObj [("$ref", .str "#")]
  let mut children := []
  let mut plain := []
  for (k,s) in props.toList do
    if s == selfRef then
      children := k :: children
      plain := (k, Json.bool true) :: plain
    else
      guard (simpleLeaf s)
      plain := (k,s) :: plain
  guard (!children.isEmpty)
  let (localSchema, unsupported) ← (JsonFront.parseSchema (.obj (root.insert "properties" (Json.mkObj plain)))).toOption
  guard unsupported.isEmpty
  pure { localSchema, children }

/-- CLI certificate: parsing failure is conservative. -/
def parsedIncludes (old new : Json) : Bool :=
  match parse? old, parse? new with
  | some a, some b => includes a b
  | _, _ => false

/-- Soundness of the actual exported function used in the CLI, including its
successful recognition of both documents as members of the grammar. -/
theorem parsedIncludes_sound {old new : Json} (h : parsedIncludes old new = true) :
    ∃ a b, parse? old = some a ∧ parse? new = some b ∧
      ∀ {v}, AcceptsTree a v → AcceptsTree b v := by
  unfold parsedIncludes at h
  cases ha : parse? old with
  | none => simp [ha] at h
  | some a =>
    cases hb : parse? new with
    | none => simp [ha, hb] at h
    | some b =>
      exact ⟨a, b, rfl, rfl, includes_sound (by simpa [ha, hb] using h)⟩

end SchemaFits.Recursive
