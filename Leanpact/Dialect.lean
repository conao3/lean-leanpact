import Leanpact.Basic

/-! Typed dialect lowering. Subschemas and reference targets have already been
parsed at their original document locations. -/

namespace Leanpact.Dialect

inductive Items where
  | uniform (schema : Option Schema)
  | tuple (slots : List Schema)

inductive Dependency where
  | names (key : String) (required : List String)
  | schema (key : String) (target : Schema)

/-- The tail keyword has no effect unless items is a tuple. -/
def Items.lower (items : Items) (extra : Option Schema) : List Schema × Option Schema :=
  match items with
  | .uniform s => ([], s)
  | .tuple slots => (slots, extra)

def Items.Holds (items : Items) (extra : Option Schema) (xs : List JVal) : Prop :=
  match items with
  | .uniform s => ∀ t, s = some t → ∀ i : Nat, ∀ x, xs[i]? = some x → Accepts t x
  | .tuple slots =>
    (∀ i : Nat, ∀ t, slots[i]? = some t → ∀ x, xs[i]? = some x → Accepts t x) ∧
    (∀ t, extra = some t → ∀ i : Nat, ∀ x, slots.length ≤ i → xs[i]? = some x → Accepts t x)

def requiredOf (ds : List Dependency) := ds.filterMap fun
  | .names k rs => some (k, rs)
  | _ => none

def schemasOf (ds : List Dependency) := ds.filterMap fun
  | .schema k t => some (k, t)
  | _ => none

def Dependency.Holds (d : Dependency) (xs : List (String × JVal)) : Prop :=
  match d with
  | .names k rs => (∃ x, (k, x) ∈ xs) → ∀ r ∈ rs, ∃ y, (r, y) ∈ xs
  | .schema k t => (∃ x, (k, x) ∈ xs) → Accepts t (.obj xs)

/-- Lower the legacy array and dependency keywords into a single core atom. -/
def lower (items : Items) (extra : Option Schema) (ds : List Dependency)
    (base : Scalar) (mult : Option Rat) (es : Option (List JVal)) (unique : Bool)
    (cont : Option (Schema × Nat × Option Nat)) (props : List (String × Schema))
    (req : List String) (add : Option Schema) (lo hi : Option Nat) (names : Option Schema) :=
  let (slots, tail) := items.lower extra
  Schema.atom base mult es slots tail unique cont props req add lo hi names
    (requiredOf ds) (schemasOf ds)

private theorem dependencies_iff (ds : List Dependency) (xs : List (String × JVal)) :
    ((∀ k rs, (k, rs) ∈ requiredOf ds → (∃ x, (k, x) ∈ xs) → ∀ r ∈ rs, ∃ y, (r, y) ∈ xs) ∧
     (∀ k t, (k, t) ∈ schemasOf ds → (∃ x, (k, x) ∈ xs) → Accepts t (.obj xs))) ↔
    ∀ d ∈ ds, d.Holds xs := by
  unfold requiredOf schemasOf
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨hn, hs⟩ d hd
    cases d with
    | names k rs => exact hn k rs ⟨_, hd, rfl⟩
    | schema k t => exact hs k t ⟨_, hd, rfl⟩
  · intro h
    constructor
    · rintro k rs ⟨d, hd, hd'⟩
      cases d with
      | names k' rs' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl⟩ := hd'
        exact h (.names k' rs') hd
      | schema k' t' => simp at hd'
    · rintro k t ⟨d, hd, hd'⟩
      cases d with
      | names k' rs' => simp at hd'
      | schema k' t' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl⟩ := hd'
        exact h (.schema k' t') hd

/-- Equivalence for arbitrary sibling constraints, including contains and uniqueness. -/
theorem lower_iff (items extra ds base mult es unique cont props req add lo hi names v) :
    Accepts (lower items extra ds base mult es unique cont props req add lo hi names) v ↔
    Accepts (.atom base mult es [] none unique cont props req add lo hi names [] []) v ∧
    (∀ xs, v = .arr xs → items.Holds extra xs) ∧
    (∀ xs, v = .obj xs → ∀ d ∈ ds, d.Holds xs) := by
  unfold lower
  rw [Accepts, Accepts]
  simp only [dependencies_iff]
  cases v <;> cases items <;> simp [Items.lower, Items.Holds] <;> grind only

/-- A Draft-07 reference replaces the schema. In later drafts both
resolved targets and all sibling assertions apply to the same value. -/
def withReferences (seven : Bool) (ref recursive : Option Schema) (siblings : List Schema) : Schema :=
  if seven && ref.isSome then ref.getD Schema.top
  else
    match ref.toList ++ recursive.toList ++ siblings with
    | [only] => only
    | parts => .allOf parts

theorem withReferences_iff (seven ref recursive siblings v) :
    Accepts (withReferences seven ref recursive siblings) v ↔
    (∀ s ∈ ref, Accepts s v) ∧
    ((seven = true ∧ ref.isSome = true) ∨
      ((∀ s ∈ recursive, Accepts s v) ∧ (∀ s ∈ siblings, Accepts s v))) := by
  have combine (parts : List Schema) :
      Accepts (match parts with | [only] => only | many => .allOf many) v ↔
      ∀ s ∈ parts, Accepts s v := by
    split
    · simp
    · rw [Accepts]
  unfold withReferences
  split
  · cases ref <;> simp_all
  · rw [combine]
    simp_all [List.mem_append, or_imp, forall_and]

/-- For an anchored static target, use the outermost anchored resource.
The enclosing resources are listed nearest first (2019-09 Core 8.2.4.2.2). -/
def recursiveTarget (anchored : α → Bool) (root : α) (outer : List α) : α :=
  if anchored root then (outer.filter anchored).getLast?.getD root else root

/-- An unanchored static target disables dynamic resolution. -/
theorem recursiveTarget_static (anchored : α → Bool) (root : α) (outer : List α)
    (h : anchored root = false) : recursiveTarget anchored root outer = root := by
  simp [recursiveTarget, h]

/-- Skip unanchored enclosing resources while retaining the last anchored target. -/
theorem recursiveTarget_step (anchored : α → Bool) (root next : α) (outer : List α) :
    recursiveTarget anchored root (next :: outer) =
      if anchored root && anchored next then recursiveTarget anchored next outer
      else recursiveTarget anchored root outer := by
  cases hr : anchored root <;> cases hn : anchored next <;>
    simp [recursiveTarget, hr, hn, -List.getLast?_filter] <;>
    cases outer.filter anchored <;> simp [List.getLast?_eq_some_getLast]

end Leanpact.Dialect
