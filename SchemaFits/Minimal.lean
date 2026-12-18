import SchemaFits.Subsume

/-!
# Globally minimal JSON counterexamples

Finite sources have an exact cover up to JSON equality. Select a least-cost
separating representative from that cover. Invariance of both acceptance and
cost under JSON equality lifts the minimum to *all* instances.
-/

namespace SchemaFits

private def bitLength (n : Nat) : Nat :=
  if n = 0 then 0 else n.log2 + 1

mutual
  /-- One per JSON node, plus Unicode scalar counts for strings and object
  keys. Numbers add the bit length of the absolute reduced numerator (zero
  for zero) and floor(log₂ denominator). The metric is independent of wire
  formatting. In particular no claim about serialized byte length is made. -/
  def JVal.witnessCost : JVal → Nat
    | .null | .bool _ => 1
    | .num q => 1 + bitLength q.num.natAbs + q.den.log2
    | .str s => 1 + s.length
    | .arr xs => 1 + JVal.arrayCost xs
    | .obj kvs => 1 + ((JVal.memberCosts kvs).map Prod.snd).sum

  /-- Array occurrences count individually, including equal values. -/
  def JVal.arrayCost : List JVal → Nat
    | [] => 0
    | x :: xs => x.witnessCost + JVal.arrayCost xs

  /-- For ordinary JSON, one key/value cost per field. Deduplicating equal
  (key, cost) pairs also makes the metric well-defined on the Lean model's
  noncanonical association lists, which can contain repeated members. -/
  def JVal.memberCosts : List (String × JVal) → List (String × Nat)
    | [] => []
    | (k,x) :: rest => (JVal.memberCosts rest).insert (k, k.length + x.witnessCost)
end

private theorem memberCosts_nodup (xs : List (String × JVal)) :
    (JVal.memberCosts xs).Nodup := by
  induction xs with
  | nil => simp [JVal.memberCosts]
  | cons kv ks ih =>
    rcases kv with ⟨k,x⟩
    simp only [JVal.memberCosts, List.insert]
    split
    · exact ih
    · rename_i hn
      exact List.nodup_cons.mpr ⟨fun h => hn (List.contains_iff_mem.mpr h), ih⟩

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem arrayCost_congr {xs ys : List JVal}
    (h : JVal.jsonEqList xs ys)
    (ih : ∀ x ∈ xs, ∀ y ∈ ys, JVal.jsonEq x y → x.witnessCost = y.witnessCost) :
    JVal.arrayCost xs = JVal.arrayCost ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [JVal.jsonEqList]
  | cons x xs rec =>
    cases ys with
    | nil => simp [JVal.jsonEqList] at h
    | cons y ys =>
      rw [JVal.jsonEqList] at h
      rw [JVal.arrayCost, JVal.arrayCost, ih x (by simp) y (by simp) h.1,
        rec h.2 (fun a ha b hb => ih a (by simp [ha]) b (by simp [hb]))]

private theorem memberCosts_has {k : String} {x : JVal} {ys : List (String × JVal)}
    (h : JVal.jsonEqObjHas k x ys)
    (ih : ∀ y, (k,y) ∈ ys → JVal.jsonEq x y → x.witnessCost = y.witnessCost) :
    (k, k.length + x.witnessCost) ∈ JVal.memberCosts ys := by
  induction ys with
  | nil => simp [JVal.jsonEqObjHas] at h
  | cons kv ys rec =>
    rcases kv with ⟨l,y⟩
    rw [JVal.jsonEqObjHas] at h
    rw [JVal.memberCosts, List.mem_insert_iff]
    rcases h with ⟨rfl, hxy⟩ | hr
    · exact Or.inl (by rw [ih y (by simp) hxy])
    · exact Or.inr (rec hr fun v hv => ih v (List.mem_cons_of_mem _ hv))

private theorem memberCosts_subset {xs ys : List (String × JVal)}
    (h : JVal.jsonEqObjSub xs ys)
    (ih : ∀ k x, (k,x) ∈ xs → ∀ y, (k,y) ∈ ys → JVal.jsonEq x y →
      x.witnessCost = y.witnessCost) :
    JVal.memberCosts xs ⊆ JVal.memberCosts ys := by
  induction xs with
  | nil => simp [JVal.memberCosts]
  | cons kv xs rec =>
    rcases kv with ⟨k,x⟩
    rw [JVal.jsonEqObjSub] at h
    intro p hp
    rw [JVal.memberCosts, List.mem_insert_iff] at hp
    rcases hp with rfl | hp
    · exact memberCosts_has h.1 (ih k x (by simp))
    · exact rec h.2 (fun l y hy => ih l y (List.mem_cons_of_mem _ hy)) hp

private theorem cost_congr_aux (n : Nat) : ∀ {a b : JVal}, sizeOf a + sizeOf b ≤ n →
    JVal.jsonEq a b → a.witnessCost = b.witnessCost := by
  induction n with
  | zero => intro a b hn; cases a <;> simp at hn
  | succ n ih =>
    intro a b hn h
    cases a <;> cases b <;> simp only [JVal.jsonEq] at h <;> try contradiction
    · rfl
    · rw [h]
    · rw [h]
    · rw [h]
    · rw [JVal.witnessCost, JVal.witnessCost]
      congr 1
      refine arrayCost_congr h ?_
      intro x hx y hy
      have := sizeOf_lt_of_mem hx
      have := sizeOf_lt_of_mem hy
      exact ih (by simp at hn; omega)
    · rw [JVal.witnessCost, JVal.witnessCost]
      congr 1
      apply perm_sum
      apply List.Perm.map
      refine (List.perm_ext_iff_of_nodup (memberCosts_nodup _) (memberCosts_nodup _)).mpr ?_
      intro p
      constructor
      · apply memberCosts_subset h.1
        intro k x hx y hy
        have := sizeOf_snd_lt_of_mem hx
        have := sizeOf_snd_lt_of_mem hy
        exact ih (by simp at hn; omega)
      · apply memberCosts_subset h.2
        intro k x hx y hy
        have := sizeOf_snd_lt_of_mem hx
        have := sizeOf_snd_lt_of_mem hy
        exact ih (by simp at hn; omega)

theorem witnessCost_jsonEq {a b : JVal} (h : JVal.jsonEq a b) :
    a.witnessCost = b.witnessCost := cost_congr_aux _ (Nat.le_refl _) h

/-- The lower bound ranges over every separating instance in the model. -/
def MinimalWitness (a b : Schema) (w : JVal) : Prop :=
  Accepts a w ∧ ¬ Accepts b w ∧
    ∀ v, Accepts a v → ¬ Accepts b v → w.witnessCost ≤ v.witnessCost

private def separates (a b : Schema) (x : JVal) : Bool :=
  validate a x && !validate b x

private theorem separates_iff {a b : Schema} {v : JVal} :
    separates a b v = true ↔ Accepts a v ∧ ¬ Accepts b v := by
  simp [separates, ← validate_iff]

/-- Select a least-cost separator. Ties use the first representative. -/
def finiteMinimum? (a b : Schema) (vs : List JVal) : Option JVal :=
  List.minOn? JVal.witnessCost (vs.filter (separates a b))

private theorem separating_representative {a b : Schema} {vs : List JVal} {v : JVal}
    (hf : finiteCandidates? a = some vs) (ha : Accepts a v) (hb : ¬ Accepts b v) :
    ∃ e ∈ vs.filter (separates a b), JVal.jsonEq v e := by
  obtain ⟨e, he, hve⟩ := finiteCandidates_cover hf ha
  exact ⟨e, List.mem_filter.mpr ⟨he, separates_iff.mpr
    ⟨(Accepts_jsonEq hve).mp ha, fun h => hb ((Accepts_jsonEq hve).mpr h)⟩⟩, hve⟩

theorem finiteMinimum_minimal {a b : Schema} {vs : List JVal} {w : JVal}
    (hf : finiteCandidates? a = some vs) (h : finiteMinimum? a b vs = some w) :
    MinimalWitness a b w := by
  unfold finiteMinimum? at h
  obtain ⟨ha, hb⟩ := separates_iff.mp (List.mem_filter.mp (List.minOn?_mem h)).2
  refine ⟨ha, hb, ?_⟩
  intro v hva hvb
  obtain ⟨e, he, hve⟩ := separating_representative hf hva hvb
  rw [witnessCost_jsonEq hve]
  have bound := List.apply_minOn_le_of_mem (f := JVal.witnessCost) he
  rw [List.minOn?_eq_some_minOn (List.ne_nil_of_mem he)] at h
  rw [Option.some.inj h] at bound
  exact bound

theorem finiteMinimum_none_iff {a b : Schema} {vs : List JVal}
    (hf : finiteCandidates? a = some vs) : finiteMinimum? a b vs = none ↔ Compatible a b := by
  constructor
  · intro hn v ha
    apply Classical.byContradiction
    intro hb
    obtain ⟨e, he, _⟩ := separating_representative hf ha hb
    have hex := List.isSome_minOn?_of_mem (f := JVal.witnessCost) he
    unfold finiteMinimum? at hn
    simp [hn] at hex
  · intro hc
    cases h : finiteMinimum? a b vs with
    | none => rfl
    | some w =>
      obtain ⟨ha, hb, _⟩ := finiteMinimum_minimal hf h
      exact (hb (hc _ ha)).elim

private theorem bitLength_mono {m n : Nat} (h : m ≤ n) : bitLength m ≤ bitLength n := by
  by_cases hm : m = 0
  · simp [hm, bitLength]
  · have hn : n ≠ 0 := by omega
    have le : m.log2 ≤ n.log2 := (Nat.le_log2 hn).mpr (Nat.le_trans (Nat.log2_self_le hm) h)
    simpa [bitLength, hm, hn] using le

private theorem integer_minimal {a b : Schema} {w : JVal} (h : integerWitness? a b = some w) :
    MinimalWitness a b w := by
  obtain ⟨n, rfl, ha, hb, hm⟩ := integerWitness_minimal h
  refine ⟨ha, hb, ?_⟩
  intro v hva hvb
  obtain ⟨z, rfl, hz⟩ := hm v hva hvb
  simpa [JVal.witnessCost] using bitLength_mono hz

/-- The source has a finite cover, or both schemas satisfy the integer
partition proof's preconditions. -/
def exactDomain (a b : Schema) : Bool := integerFragment a b || (finiteCandidates? a).isSome

/-- On the exact domain this returns a global minimum or no separator.
Prioritize the integer partition even for a finite source. Among integer
witnesses of equal bit length this guarantees minimum absolute value. -/
def exactMinimum? (a b : Schema) : Option JVal :=
  if integerFragment a b then integerWitness? a b
  else
    match finiteCandidates? a with
    | some vs => finiteMinimum? a b vs
    | none => none

theorem exactMinimum_minimal {a b : Schema} {w : JVal}
    (h : exactMinimum? a b = some w) : MinimalWitness a b w := by
  unfold exactMinimum? at h
  split at h
  · exact integer_minimal h
  · split at h
    · exact finiteMinimum_minimal ‹_› h
    · contradiction

theorem exactMinimum_none_iff {a b : Schema} (hex : exactDomain a b = true) :
    exactMinimum? a b = none ↔ Compatible a b := by
  unfold exactMinimum?
  split
  · exact integerWitness_none_iff ‹_›
  · rename_i hi
    cases hf : finiteCandidates? a with
    | some vs => exact finiteMinimum_none_iff hf
    | none => simp [exactDomain, hi, hf] at hex

/-- Parsed JSON always supplies unique keys. The Lean API can also be
called on arbitrary values, so state this premise for the exact cover. -/
def WellFormedCover (a : Schema) : Prop :=
  ∀ vs, finiteCandidates? a = some vs → ∀ v ∈ vs, v.uniqueKeys = true

theorem exactMinimum_uniqueKeys {a b : Schema} {w : JVal}
    (hk : WellFormedCover a) (h : exactMinimum? a b = some w) : w.uniqueKeys = true := by
  unfold exactMinimum? at h
  split at h
  · obtain ⟨_, rfl, _⟩ := integerWitness_minimal h
    rfl
  · split at h
    · exact hk _ ‹_› w (List.mem_filter.mp (List.minOn?_mem h)).1
    · contradiction

/-- Executable check that `w` is a genuine JSON counterexample to `Compatible a b`. -/
def IsWitness (a b : Schema) (w : JVal) : Bool :=
  validate a w && !validate b w && w.uniqueKeys

/-- Recheck a caller-supplied instance (e.g. parsed serialized JSON) against
the proved minimum. This also certifies ties with different JSON values. -/
def minimalWitnessB (a b : Schema) (w : JVal) : Bool :=
  IsWitness a b w && (exactMinimum? a b).any (fun m => decide (w.witnessCost ≤ m.witnessCost))

theorem minimalWitnessB_sound {a b : Schema} {w : JVal}
    (h : minimalWitnessB a b w = true) : MinimalWitness a b w ∧ w.uniqueKeys = true := by
  simp only [minimalWitnessB, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, m, hm, hle⟩ := h
  change (separates a b w && w.uniqueKeys) = true at hw
  simp only [Bool.and_eq_true, separates_iff] at hw
  exact ⟨⟨hw.1.1, hw.1.2, fun v ha hb => Nat.le_trans hle
    ((exactMinimum_minimal hm).2.2 v ha hb)⟩, hw.2⟩

/-- In the exact domain the certificate recognizes every minimum, including
a different representative produced by serializing and parsing a witness. -/
theorem minimalWitnessB_iff {a b : Schema} {w : JVal} (hex : exactDomain a b = true) :
    minimalWitnessB a b w = true ↔ MinimalWitness a b w ∧ w.uniqueKeys = true := by
  refine ⟨minimalWitnessB_sound, ?_⟩
  rintro ⟨⟨ha, hb, hm⟩, hk⟩
  have hw : IsWitness a b w = true :=
    Bool.and_eq_true_iff.mpr ⟨separates_iff.mpr ⟨ha, hb⟩, hk⟩
  cases h : exactMinimum? a b with
  | none => exact (hb ((exactMinimum_none_iff hex).mp h _ ha)).elim
  | some v =>
    obtain ⟨hva, hvb, _⟩ := exactMinimum_minimal h
    simp [minimalWitnessB, hw, h, hm v hva hvb]

end SchemaFits
