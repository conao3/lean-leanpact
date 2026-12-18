import SchemaFits.Check

/-!
# Relating the two languages

A difference is established as soon as either inclusion has a counterexample.
Strict widening or narrowing requires a proof of the opposite inclusion too.
-/

namespace SchemaFits

inductive Change where
  | equivalent | widened | narrowed | incomparable | different | unknown
  deriving BEq, Repr

/-- Meaning of a comparison on all instances, independent of the search. -/
def Change.Holds (old new : Schema) : Change → Prop
  | .equivalent => ∀ v, Accepts old v ↔ Accepts new v
  | .widened => Compatible old new ∧ ¬ Compatible new old
  | .narrowed => Compatible new old ∧ ¬ Compatible old new
  | .incomparable => ¬ Compatible old new ∧ ¬ Compatible new old
  | .different => ¬ (∀ v, Accepts old v ↔ Accepts new v)
  | .unknown => True

/-- True denotes a proof of inclusion. False denotes a verified separator. -/
def classifyChange : Option Bool → Option Bool → Change
  | some true, some true => .equivalent
  | some true, some false => .widened
  | some false, some true => .narrowed
  | some false, some false => .incomparable
  | some false, none | none, some false => .different
  | _, _ => .unknown

def Verdict.inclusion? : Verdict → Option Bool
  | .compatible => some true
  | .incompatible _ => some false
  | .unknown => none

/-- The same classification used by the CLI, with the precise meaning of each
direction made explicit. An incomplete comparison cannot imply strict inclusion. -/
theorem classifyChange_sound {a b : Schema} {forward reverse : Option Bool}
    (hf : ∀ x, forward = some x → (x = true ↔ Compatible a b))
    (hr : ∀ x, reverse = some x → (x = true ↔ Compatible b a)) :
    Change.Holds a b (classifyChange forward reverse) := by
  cases forward with
  | none =>
    cases reverse with
    | none => trivial
    | some r =>
      cases r
      · exact fun h => Bool.false_ne_true ((hr _ rfl).mpr fun v => (h v).mpr)
      · trivial
  | some f =>
    have h := hf _ rfl
    cases reverse with
    | none =>
      cases f
      · exact fun eq => Bool.false_ne_true (h.mpr fun v => (eq v).mp)
      · trivial
    | some r =>
      have k := hr _ rfl
      cases f <;> cases r
      · exact ⟨fun u => Bool.false_ne_true (h.mpr u), fun u => Bool.false_ne_true (k.mpr u)⟩
      · exact ⟨k.mp rfl, fun u => Bool.false_ne_true (h.mpr u)⟩
      · exact ⟨h.mp rfl, fun u => Bool.false_ne_true (k.mpr u)⟩
      · exact fun v => ⟨h.mp rfl v, k.mp rfl v⟩

private theorem inclusion_decided (a b : Schema) (x : Bool)
    (h : (check a b).inclusion? = some x) : x = true ↔ Compatible a b := by
  cases he : check a b with
  | compatible =>
    simp [he, Verdict.inclusion?] at h
    exact ⟨fun _ => check_compatible_sound he, fun _ => h⟩
  | incompatible w =>
    have hw := check_incompatible_sound he
    simp [he, Verdict.inclusion?] at h
    exact ⟨fun eq => False.elim (Bool.false_ne_true (h.symm.trans eq)),
      fun sub => False.elim (hw.2 (sub w hw.1))⟩
  | unknown => simp [he, Verdict.inclusion?] at h

def compareSchemas (old new : Schema) : Change :=
  classifyChange (check old new).inclusion? (check new old).inclusion?

theorem compareSchemas_sound (old new : Schema) :
    Change.Holds old new (compareSchemas old new) :=
  classifyChange_sound (inclusion_decided old new) (inclusion_decided new old)

/-- When both directions are decidable, the comparison determines the exact
relation between the languages. -/
theorem compareSchemas_exact {a b : Schema}
    (hab : exactDomain a b = true) (hba : exactDomain b a = true)
    (ha : WellFormedCover a) (hb : WellFormedCover b) :
    compareSchemas a b ≠ .different ∧ compareSchemas a b ≠ .unknown := by
  have hf := check_exact_decisive hab ha
  have hr := check_exact_decisive hba hb
  unfold compareSchemas
  cases h : check a b <;> cases k : check b a <;>
    simp_all [Verdict.inclusion?, classifyChange]

end SchemaFits
