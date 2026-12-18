import SchemaFits.ScalarSubsume

/-!
# Exact inclusion on integer domains

A cut at `k` distinguishes the integers below `k` from the integers at or above it.
The two schemas' cuts partition the *entire* integer line into intervals.
The point closest to zero in each interval is zero, a positive cut, or one less
than a nonpositive cut. We test only these representatives, independently of
the sizes of the bounds. The proof works directly with `Accepts`; in particular
`oneOf` counts matching branches with multiplicity.
-/

namespace SchemaFits

/-- Every branch relevant to an integer must be constant between successive
cuts. Divisibility can oscillate inside an interval, so exclude it here. -/
def integerPartitionable : Schema → Bool
  | .atom _ mult _ _ _ _ _ _ _ _ _ _ _ _ _ => mult.isNone
  | .allOf xs | .anyOf xs | .oneOf xs => xs.attach.all fun s => integerPartitionable s.1
  | .not s | .unevalProps s _ | .unevalItems s _ => integerPartitionable s
  | .cond i t e => integerPartitionable i &&
      (match t with | none => true | some s => integerPartitionable s) &&
      (match e with | none => true | some s => integerPartitionable s)
  | .pattern _ | .patProps _ _ _ => true
  termination_by s => sizeOf s
  decreasing_by
    all_goals first | (have := sizeOf_lt_of_mem s.2; simp; omega) | (simp <;> omega)

/-- A sufficient syntactic check that a successful validation forces an
integer. A single integer conjunct suffices, even with arbitrarily nested
Boolean combinations of untyped bounds elsewhere in the formula. -/
def integerSource : Schema → Bool
  | .atom b _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    !(b.types.null || b.types.bool || b.types.frac || b.types.str || b.types.arr || b.types.obj) ||
    b.enum.any (fun es => es.all (fun p => decide (p.toJVal.kind = .int)))
  | .allOf xs => xs.attach.any fun s => integerSource s.1
  | .anyOf xs | .oneOf xs => xs.attach.all fun s => integerSource s.1
  | .unevalProps s _ | .unevalItems s _ => integerSource s
  | .cond _ (some t) (some e) => integerSource t && integerSource e
  | _ => false
  termination_by s => sizeOf s
  decreasing_by
    all_goals first | (have := sizeOf_lt_of_mem s.2; simp; omega) | (simp; omega)

/-- The exact fragment requires a source restricted to integers. The target
may freely accept non-integers, as those cannot violate this inclusion. -/
def integerFragment (a b : Schema) : Bool :=
  integerSource a && integerPartitionable a && integerPartitionable b

private def pointCuts : JVal → List Int
  | .num q => if q.den = 1 then [q.num, q.num + 1] else []
  | _ => []

private def atomCuts (s : Scalar) (es : Option (List JVal)) : List Int :=
  (intLo s.lower).toList ++ ((intHi s.upper).toList.map (· + 1)) ++
  ((s.enum.getD []).flatMap (fun p => pointCuts p.toJVal)) ++
  ((es.getD []).flatMap pointCuts)

private def integerCuts : Schema → List Int
  | .atom b _ es _ _ _ _ _ _ _ _ _ _ _ _ => atomCuts b es
  | .allOf xs | .anyOf xs | .oneOf xs => xs.flatMap integerCuts
  | .not s | .unevalProps s _ | .unevalItems s _ => integerCuts s
  | .cond i t e => integerCuts i ++
      (match t with | none => [] | some s => integerCuts s) ++
      (match e with | none => [] | some s => integerCuts s)
  | .pattern _ | .patProps _ _ _ => []
  termination_by s => sizeOf s

private def SameCell (cs : List Int) (x y : Int) : Prop :=
  ∀ k ∈ cs, k ≤ x ↔ k ≤ y

private theorem SameCell.append {cs ds : List Int} {x y : Int} :
    SameCell (cs ++ ds) x y ↔ SameCell cs x y ∧ SameCell ds x y := by
  simp only [SameCell, List.mem_append, or_imp, forall_and]

private theorem SameCell.child {α : Type} {xs : List α} {f : α → List Int}
    {x y : Int} (h : SameCell (xs.flatMap f) x y) {s : α} (hs : s ∈ xs) :
    SameCell (f s) x y := fun k hk => h k (List.mem_flatMap.mpr ⟨s,hs,hk⟩)

private theorem SameCell.point {v : JVal} {x y : Int} (h : SameCell (pointCuts v) x y) :
    v = .num (x : Rat) ↔ v = .num (y : Rat) := by
  cases v with
  | num q =>
    by_cases hd : q.den = 1
    · have hlo := h q.num (by simp [pointCuts, hd])
      have hhi := h (q.num + 1) (by simp [pointCuts, hd])
      rw [rat_eq_intCast_of_den_eq_one hd]
      simp only [JVal.num.injEq, Rat.intCast_inj]
      omega
    · simp only [JVal.num.injEq]
      constructor <;> intro heq <;> subst q <;> simp at hd
  | _ => simp

private def nearestEdge (k : Int) : Int := if k ≤ 0 then k - 1 else k

private theorem cellRepresentative (cs : List Int) (z : Int) :
    ∃ r ∈ 0 :: cs.map nearestEdge,
      (0 ≤ r ∧ r ≤ z ∨ z ≤ r ∧ r ≤ 0) ∧ SameCell cs z r := by
  induction cs with
  | nil => exact ⟨0, by simp, by omega, by simp [SameCell]⟩
  | cons c cs ih =>
    obtain ⟨r, hr, hbetween, hcell⟩ := ih
    by_cases hc : c ≤ z ↔ c ≤ r
    · exact ⟨r, by simpa only [List.map_cons, List.mem_cons] using
        (show r = 0 ∨ r = nearestEdge c ∨ r ∈ cs.map nearestEdge from
          (List.mem_cons.mp hr).imp_right Or.inr),
        hbetween, by simpa [SameCell, hc] using hcell⟩
    · refine ⟨nearestEdge c, by simp, ?_, ?_⟩
      · unfold nearestEdge; split <;> omega
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · unfold nearestEdge; split <;> omega
        · have := hcell k hk
          unfold nearestEdge; split <;> omega

private theorem SameCell.atom {b : Scalar} {es : Option (List JVal)} {x y : Int}
    (h : SameCell (atomCuts b es) x y) :
    (ScalarAccepts b (.num (x : Rat)) ∧
      (∀ vs, es = some vs → ∃ v ∈ vs, JVal.jsonEq (.num (x : Rat)) v)) ↔
    (ScalarAccepts b (.num (y : Rat)) ∧
      (∀ vs, es = some vs → ∃ v ∈ vs, JVal.jsonEq (.num (y : Rat)) v)) := by
  simp only [atomCuts, SameCell.append] at h
  obtain ⟨⟨⟨hl, hu⟩, hp⟩, he⟩ := h
  have lo : LowerOk b.lower (x : Rat) ↔ LowerOk b.lower (y : Rat) := by
    rw [intLo_iff, intLo_iff]
    exact forall_congr' fun l => forall_congr' fun hl' => hl l (Option.mem_toList.mpr hl')
  have hi : UpperOk b.upper (x : Rat) ↔ UpperOk b.upper (y : Rat) := by
    rw [intHi_iff, intHi_iff]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    have := hu (k+1) (List.mem_map.mpr ⟨k, Option.mem_toList.mpr hk, rfl⟩)
    omega
  refine and_congr ?_ ?_
  · simp [ScalarAccepts, JVal.kind, lo, hi]
    intro _ _ _
    refine forall_congr' fun ps => forall_congr' fun hps => ?_
    apply exists_congr
    intro p
    apply and_congr_right
    intro hmem
    exact (hp.child (s := p) (by simpa [hps] using hmem)).point
  · refine forall_congr' fun vs => forall_congr' fun hvs =>
      exists_congr fun v => and_congr_right fun hv => ?_
    have eq := (he.child (s := v) (by simpa [hvs] using hv)).point
    cases v <;> simp [JVal.jsonEq, eq_comm] at eq ⊢
    exact eq

private theorem integerCell_congr_aux (n : Nat) :
    ∀ {s : Schema} {x y : Int}, sizeOf s ≤ n → integerPartitionable s = true →
      SameCell (integerCuts s) x y → (Accepts s (.num (x : Rat)) ↔ Accepts s (.num (y : Rat))) := by
  induction n with
  | zero =>
    intro s x y hn
    cases s <;> simp at hn
  | succ n ih =>
    intro s x y hn hs hc
    cases s with
    | atom b m es pref items uniq cont props req add minP maxP pn dr ds =>
      simp [integerPartitionable] at hs
      subst m
      rw [Accepts, Accepts]
      simp only [integerCuts] at hc
      simpa [MultipleOfOk] using hc.atom
    | allOf xs =>
      rw [Accepts, Accepts]
      simp only [integerPartitionable, List.all_eq_true] at hs
      simp only [integerCuts] at hc
      refine forall_congr' fun s => forall_congr' fun h => ?_
      exact ih (by have := sizeOf_lt_of_mem h; simp at hn; omega)
        (hs ⟨s,h⟩ (List.mem_attach ..)) (hc.child h)
    | anyOf xs =>
      rw [Accepts, Accepts]
      simp only [integerPartitionable, List.all_eq_true] at hs
      simp only [integerCuts] at hc
      refine exists_congr fun s => ?_
      exact ih (by have := sizeOf_lt_of_mem s.2; simp at hn; omega)
        (hs s (List.mem_attach ..)) (hc.child s.2)
    | oneOf xs =>
      rw [Accepts, Accepts]
      simp only [integerPartitionable, List.all_eq_true] at hs
      simp only [integerCuts] at hc
      refine countSat_iff_congr fun s h => ?_
      exact ih (by have := sizeOf_lt_of_mem s.2; simp at hn; omega)
        (hs s h) (hc.child s.2)
    | not s =>
      rw [Accepts, Accepts]
      rw [integerPartitionable] at hs
      rw [integerCuts] at hc
      exact not_congr (ih (by simp at hn; omega) hs hc)
    | unevalProps inner _ | unevalItems inner _ =>
      rw [integerPartitionable] at hs
      rw [integerCuts] at hc
      simpa [Accepts] using ih (by simp at hn; omega) hs hc
    | pattern _ | patProps _ _ _ => simp [Accepts]
    | cond i t e =>
      unfold integerPartitionable at hs
      simp only [Bool.and_eq_true] at hs
      unfold integerCuts at hc
      simp only [SameCell.append] at hc
      rw [Accepts, Accepts]
      have hif := ih (by simp at hn; omega) hs.1.1 hc.1.1
      refine and_congr (imp_congr hif ?_) (imp_congr (not_congr hif) ?_)
      · refine forall_congr' fun s => forall_congr' fun ht => ?_
        subst t
        exact ih (by simp at hn; omega) hs.1.2 hc.1.2
      · refine forall_congr' fun s => forall_congr' fun he => ?_
        subst e
        exact ih (by simp at hn; omega) hs.2 hc.2

private theorem integerSource_aux (n : Nat) :
    ∀ {s : Schema} {v : JVal}, sizeOf s ≤ n → integerSource s = true → Accepts s v →
      ∃ z : Int, v = .num (z : Rat) := by
  induction n with
  | zero =>
    intro s v hn
    cases s <;> simp at hn
  | succ n ih =>
    intro s v hn hs ha
    cases s with
    | atom b m es pref items uniq cont props req add minP maxP pn dr ds =>
      rw [Accepts] at ha
      have hk : v.kind = .int := by
        simp only [integerSource, Bool.or_eq_true, Option.any_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hs
        rcases hs with ht | ⟨ps, hp, hps⟩
        · have ht' := ha.1.1
          simp at ht
          cases hv : v.kind <;> simp [hv, Kinds.allows, ht] at ht' ⊢
        · obtain ⟨p, hm, rfl⟩ := ha.1.2.2.2.2 ps hp
          exact hps p hm
      cases v with
      | num q =>
        have hq : q.den = 1 := by simpa [JVal.kind] using hk
        exact ⟨q.num, congrArg JVal.num (rat_eq_intCast_of_den_eq_one hq)⟩
      | _ => contradiction
    | allOf xs =>
      rw [Accepts] at ha
      simp only [integerSource, List.any_eq_true] at hs
      obtain ⟨s, _, hs⟩ := hs
      exact ih (by have := sizeOf_lt_of_mem s.2; simp at hn; omega) hs (ha s.1 s.2)
    | anyOf xs =>
      rw [Accepts] at ha
      simp only [integerSource, List.all_eq_true] at hs
      obtain ⟨s, ha⟩ := ha
      exact ih (by have := sizeOf_lt_of_mem s.2; simp at hn; omega)
        (hs s (List.mem_attach ..)) ha
    | oneOf xs =>
      have hval := (validate_iff _ _).mpr ha
      rw [validate, beq_iff_eq] at hval
      have hpos := List.countP_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hval.symm)
      obtain ⟨s, hmem, hv⟩ := hpos
      simp only [integerSource, List.all_eq_true] at hs
      exact ih (by have := sizeOf_lt_of_mem s.2; simp at hn; omega)
        (hs s hmem) ((validate_iff _ _).mp hv)
    | cond i t e =>
      rw [Accepts] at ha
      cases t <;> cases e <;> simp [integerSource] at hs
      by_cases h : Accepts i v
      · exact ih (by simp at hn; omega) hs.1 (ha.1 h _ rfl)
      · exact ih (by simp at hn; omega) hs.2 (ha.2 h _ rfl)
    | unevalProps inner _ | unevalItems inner _ =>
      rw [integerSource] at hs
      rw [Accepts] at ha
      exact ih (by simp at hn; omega) hs ha.1
    | _ => simp [integerSource] at hs

private def integerRepresentatives (a b : Schema) : List Int :=
  (0 :: (integerCuts a ++ integerCuts b).map nearestEdge).eraseDups

private def separatesInt (a b : Schema) (z : Int) : Bool :=
  validate a (.num (z : Rat)) && !validate b (.num (z : Rat))

private theorem separatesInt_iff (a b : Schema) (z : Int) :
    separatesInt a b z = true ↔
      Accepts a (.num (z : Rat)) ∧ ¬ Accepts b (.num (z : Rat)) := by
  simp only [separatesInt, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    validate_iff]

/-- Every counterexample has a representative in its cell no farther from
zero. The argument covers the two unbounded tails as well as finite cells. -/
private theorem integerSeparator_cover {a b : Schema} {v : JVal}
    (h : integerFragment a b = true) (ha : Accepts a v) (hb : ¬ Accepts b v) :
    ∃ z : Int, v = .num (z : Rat) ∧
      ∃ r ∈ integerRepresentatives a b, separatesInt a b r = true ∧ r.natAbs ≤ z.natAbs := by
  simp only [integerFragment, Bool.and_eq_true] at h
  obtain ⟨z, rfl⟩ := integerSource_aux _ (Nat.le_refl _) h.1.1 ha
  obtain ⟨r, hr, hnear, hcell⟩ := cellRepresentative (integerCuts a ++ integerCuts b) z
  have ⟨c₁, c₂⟩ := SameCell.append.mp hcell
  refine ⟨z, rfl, r, List.mem_eraseDups.mpr hr, ?_, by omega⟩
  exact (separatesInt_iff _ _ _).mpr
    ⟨(integerCell_congr_aux _ (Nat.le_refl _) h.1.2 c₁).mp ha,
     fun hbr => hb ((integerCell_congr_aux _ (Nat.le_refl _) h.2 c₂).mpr hbr)⟩

/-- A globally least absolute-value separating integer on the recognized
fragment. Outside the fragment this method makes no claim and returns none. -/
def integerWitness? (a b : Schema) : Option JVal :=
  if integerFragment a b then
    (((integerRepresentatives a b).filter (separatesInt a b)).minOn? Int.natAbs).map
      (fun z : Int => .num (z : Rat))
  else none

/-- The returned integer is a genuine counterexample and minimizes absolute
value over *all* separating JSON instances. Ties use traversal order. -/
theorem integerWitness_minimal {a b : Schema} {w : JVal}
    (h : integerWitness? a b = some w) :
    ∃ n : Int, w = .num (n : Rat) ∧ Accepts a w ∧ ¬ Accepts b w ∧
      ∀ v, Accepts a v → ¬ Accepts b v →
        ∃ z : Int, v = .num (z : Rat) ∧ n.natAbs ≤ z.natAbs := by
  unfold integerWitness? at h
  split at h
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    have hsep := (List.mem_filter.mp (List.minOn?_mem hn)).2
    have hw := (separatesInt_iff _ _ _).mp hsep
    refine ⟨n, rfl, hw.1, hw.2, ?_⟩
    intro v ha hb
    obtain ⟨z, heq, r, hr, hs, hle⟩ := integerSeparator_cover ‹_› ha hb
    refine ⟨z, heq, Nat.le_trans ?_ hle⟩
    rw [← List.minOn_eq_of_minOn?_eq_some hn]
    exact List.apply_minOn_le_of_mem (List.mem_filter.mpr ⟨hr, hs⟩)
  · contradiction

private theorem no_integer_separator_iff {a b : Schema} (h : integerFragment a b = true) :
    (integerRepresentatives a b).filter (separatesInt a b) = [] ↔ Compatible a b := by
  rw [List.filter_eq_nil_iff]
  constructor
  · intro hf v ha
    apply Classical.byContradiction
    intro hb
    obtain ⟨_, _, r, hr, hs, _⟩ := integerSeparator_cover h ha hb
    exact hf r hr hs
  · intro hab r _ hr
    obtain ⟨ha, hb⟩ := (separatesInt_iff _ _ _).mp hr
    exact hb (hab _ ha)

/-- Completeness of the integer witness search on its exact fragment. -/
theorem integerWitness_none_iff {a b : Schema} (h : integerFragment a b = true) :
    integerWitness? a b = none ↔ Compatible a b := by
  rw [← no_integer_separator_iff h]
  simp only [integerWitness?, h, ite_true, List.minOn?_eq_ite]
  split <;> simp_all

/-- Test the representatives with short-circuiting on the first separation. -/
def integerSubsumes (a b : Schema) : Bool :=
  integerFragment a b && !(integerRepresentatives a b).any (separatesInt a b)

/-- Soundness holds without any assumptions on either schema. -/
theorem integerSubsumes_sound {a b : Schema} (h : integerSubsumes a b = true) :
    Compatible a b := by
  simp only [integerSubsumes, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [← no_integer_separator_iff h.1, List.filter_eq_nil_iff]
  intro x hx hs
  have hall := List.any_eq_true.mpr ⟨x, hx, hs⟩
  simp [h.2] at hall

/-- Both directions hold for every pair recognized by the executable guard. -/
theorem integerSubsumes_iff {a b : Schema} (h : integerFragment a b = true) :
    integerSubsumes a b = true ↔ Compatible a b := by
  refine ⟨integerSubsumes_sound, fun hab => ?_⟩
  rw [← no_integer_separator_iff h, List.filter_eq_nil_iff] at hab
  simp [integerSubsumes, h, List.any_eq_false]
  intro x hx
  simpa using hab x hx

end SchemaFits
