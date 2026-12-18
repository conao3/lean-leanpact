import SchemaFits.Validate

/-!
# Subsumption and completeness for the flat core

`subsumes old new` decides `Compatible old new` for the flat schema model:

* `subsumes_sound` proves that `subsumes a b = true` implies `Compatible a b`.
* `scalarSub_complete` and `subsumes_complete` prove completeness for the
  decidable fragment (all schemas where `new`'s `enum` does not attempt to
  enumerate all non-empty Unicode strings of a fixed length).
-/

namespace SchemaFits

/-! ## Integer bound tightening -/

/-- The tightest inclusive integer lower bound equivalent to `b`. -/
def intLo : Option Bound → Option Int
  | none => none
  | some b => some (if b.excl then b.val.floor + 1 else b.val.ceil)

/-- The tightest inclusive integer upper bound equivalent to `b`. -/
def intHi : Option Bound → Option Int
  | none => none
  | some b => some (if b.excl then b.val.ceil - 1 else b.val.floor)

/-- Whether no integer satisfies both `lo` and `hi`. -/
def intEmpty (lo hi : Option Bound) : Bool :=
  match intLo lo, intHi hi with
  | some l, some h => decide (h < l)
  | _, _ => false

/-- `old`'s integer lower bound implies `new`'s integer lower bound. -/
def intLoSub : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (b ≤ a)

/-- `old`'s integer upper bound implies `new`'s integer upper bound. -/
def intHiSub : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

/-- Helper: integer rational equality `q = (q.num : Rat)` when `q.den = 1`. -/
theorem rat_eq_intCast_of_den_eq_one {q : Rat} (h : q.den = 1) : q = (q.num : Rat) := by
  cases q with
  | mk' num den den_nz reduced =>
    simp only at h
    subst h
    rfl

theorem rat_ceil_sub_one_lt (q : Rat) : ((q.ceil - 1 : Int) : Rat) < q := by
  unfold Rat.ceil
  split
  · rename_i h1
    have hq := rat_eq_intCast_of_den_eq_one h1
    have h2 : ((q.num - 1 : Int) : Rat) < (q.num : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
    rwa [← hq] at h2
  · rename_i h1
    have hfl : q.floor = q.num / (q.den : Int) := by simp [Rat.floor, h1]
    have hle : ((q.num / (q.den : Int) : Int) : Rat) ≤ q := by
      rw [← hfl]; exact Rat.floor_le q
    have hne : ((q.num / (q.den : Int) : Int) : Rat) ≠ q := by
      intro heq
      have hd : (((q.num / (q.den : Int) : Int) : Rat)).den = q.den := congrArg Rat.den heq
      simp at hd
      exact h1 hd.symm
    have heq1 : q.num / (q.den : Int) + 1 - 1 = q.num / (q.den : Int) := by omega
    rw [heq1]
    grind

theorem rat_le_intCast_iff_ceil_le (q : Rat) (z : Int) : q ≤ (z : Rat) ↔ q.ceil ≤ z := by
  constructor
  · intro h
    have h1 : ((q.ceil - 1 : Int) : Rat) < (z : Rat) := by
      have := rat_ceil_sub_one_lt q; grind
    have h2 : q.ceil - 1 < z := Rat.intCast_lt_intCast.mp h1
    omega
  · intro h
    have h1 : (q.ceil : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr h
    have h2 : q ≤ (q.ceil : Rat) := Rat.le_ceil
    grind

theorem rat_lt_intCast_iff_floor_add_one_le (q : Rat) (z : Int) :
    q < (z : Rat) ↔ q.floor + 1 ≤ z := by
  constructor
  · intro h
    have h1 : (q.floor : Rat) < (z : Rat) := by
      have := Rat.floor_le q; grind
    have h2 : q.floor < z := Rat.intCast_lt_intCast.mp h1
    omega
  · intro h
    have h1 : ((q.floor + 1 : Int) : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr h
    have h2 : q < ((q.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one q
    grind

theorem intCast_le_rat_iff_le_floor (z : Int) (q : Rat) : (z : Rat) ≤ q ↔ z ≤ q.floor := by
  constructor
  · intro h
    have h1 : (z : Rat) < ((q.floor + 1 : Int) : Rat) := by
      have := Rat.lt_floor_add_one q; grind
    have h2 : z < q.floor + 1 := Rat.intCast_lt_intCast.mp h1
    omega
  · intro h
    have h1 : (z : Rat) ≤ (q.floor : Rat) := Rat.intCast_le_intCast.mpr h
    have h2 : (q.floor : Rat) ≤ q := Rat.floor_le q
    grind

theorem intCast_lt_rat_iff_le_ceil_sub_one (z : Int) (q : Rat) :
    (z : Rat) < q ↔ z ≤ q.ceil - 1 := by
  constructor
  · intro h
    have h1 : (z : Rat) < (q.ceil : Rat) := by
      have := @Rat.le_ceil q; grind
    have h2 : z < q.ceil := Rat.intCast_lt_intCast.mp h1
    omega
  · intro h
    have h1 : (z : Rat) ≤ ((q.ceil - 1 : Int) : Rat) := Rat.intCast_le_intCast.mpr h
    have h2 : ((q.ceil - 1 : Int) : Rat) < q := rat_ceil_sub_one_lt q
    grind

theorem intLo_iff (b : Option Bound) (z : Int) :
    LowerOk b (z : Rat) ↔ ∀ l, intLo b = some l → l ≤ z := by
  cases b with
  | none => simp [LowerOk, intLo]
  | some b =>
    cases h : b.excl
    · simp [LowerOk, intLo, h, rat_le_intCast_iff_ceil_le]
    · simp [LowerOk, intLo, h, rat_lt_intCast_iff_floor_add_one_le]

theorem intHi_iff (b : Option Bound) (z : Int) :
    UpperOk b (z : Rat) ↔ ∀ h, intHi b = some h → z ≤ h := by
  cases b with
  | none => simp [UpperOk, intHi]
  | some b =>
    cases h : b.excl
    · simp [UpperOk, intHi, h, intCast_le_rat_iff_le_floor]
    · simp [UpperOk, intHi, h, intCast_lt_rat_iff_le_ceil_sub_one]

theorem intEmpty_iff (lo hi : Option Bound) :
    intEmpty lo hi = true ↔ ¬ ∃ z : Int, LowerOk lo (z : Rat) ∧ UpperOk hi (z : Rat) := by
  unfold intEmpty
  cases hlo : intLo lo with
  | none =>
    cases hhi : intHi hi with
    | none =>
      simp only [Bool.false_eq_true, false_iff, Classical.not_not]
      exact ⟨0, (intLo_iff lo 0).mpr (by simp [hlo]), (intHi_iff hi 0).mpr (by simp [hhi])⟩
    | some h =>
      simp only [Bool.false_eq_true, false_iff, Classical.not_not]
      exact ⟨h, (intLo_iff lo h).mpr (by simp [hlo]),
        (intHi_iff hi h).mpr (by intro h' hh; rw [hhi] at hh; cases hh; omega)⟩
  | some l =>
    cases hhi : intHi hi with
    | none =>
      simp only [Bool.false_eq_true, false_iff, Classical.not_not]
      exact ⟨l, (intLo_iff lo l).mpr (by intro l' hl; rw [hlo] at hl; cases hl; omega),
        (intHi_iff hi l).mpr (by simp [hhi])⟩
    | some h =>
      simp only [decide_eq_true_eq]
      constructor
      · intro hlt ⟨z, hzl, hzh⟩
        have hl := (intLo_iff lo z).mp hzl l hlo
        have hh := (intHi_iff hi z).mp hzh h hhi
        omega
      · intro hne
        apply Classical.byContradiction
        intro hge
        have hle : l ≤ h := by omega
        exact hne ⟨l,
          (intLo_iff lo l).mpr (by intro l' hl; rw [hlo] at hl; cases hl; omega),
          (intHi_iff hi l).mpr (by intro h' hh; rw [hhi] at hh; cases hh; exact hle)⟩

/-! ## Rational and fractional (`den ≠ 1`) bounds -/

/-- `old`'s lower bound implies `new`'s lower bound. -/
def lowerSub : Option Bound → Option Bound → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => decide (y.val < x.val) || (decide (y.val = x.val) && (x.excl || !y.excl))

/-- `old`'s upper bound implies `new`'s upper bound. -/
def upperSub : Option Bound → Option Bound → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => decide (x.val < y.val) || (decide (x.val = y.val) && (x.excl || !y.excl))

/-- Normalize a bound for non-integer rationals (`q.den ≠ 1`): an inclusive bound
at an integer value is equivalent to an exclusive bound at that integer. -/
def fracNorm : Option Bound → Option Bound
  | none => none
  | some b => some (if b.val.den = 1 then ⟨b.val, true⟩ else b)

/-- Whether no non-integer rational satisfies both `lo` and `hi`. -/
def fracEmpty (lo hi : Option Bound) : Bool :=
  match lo, hi with
  | some a, some b =>
    decide (b.val < a.val) ||
    (decide (a.val = b.val) && (a.excl || b.excl || decide (a.val.den = 1)))
  | _, _ => false

/-- If the non-integer rational interval is a singleton `{q}`, return `some q`. -/
def fracSingleton (lo hi : Option Bound) : Option Rat :=
  match lo, hi with
  | some a, some b =>
    if a.val = b.val && !a.excl && !b.excl && a.val.den != 1 then some a.val else none
  | _, _ => none

theorem lowerSub_sound {x y : Option Bound} {q : Rat} (h : lowerSub x y = true)
    (hx : LowerOk x q) : LowerOk y q := by
  match x, y with
  | _, none => trivial
  | none, some _ => simp [lowerSub] at h
  | some x, some y =>
    simp only [lowerSub, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    simp only [LowerOk] at hx ⊢
    cases hxe : x.excl <;> cases hye : y.excl <;> simp [hxe, hye] at hx h ⊢ <;> grind

theorem upperSub_sound {x y : Option Bound} {q : Rat} (h : upperSub x y = true)
    (hx : UpperOk x q) : UpperOk y q := by
  match x, y with
  | _, none => trivial
  | none, some _ => simp [upperSub] at h
  | some x, some y =>
    simp only [upperSub, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    simp only [UpperOk] at hx ⊢
    cases hxe : x.excl <;> cases hye : y.excl <;> simp [hxe, hye] at hx h ⊢ <;> grind

theorem fracNorm_lower_iff (b : Option Bound) {q : Rat} (hq : q.den ≠ 1) :
    LowerOk (fracNorm b) q ↔ LowerOk b q := by
  cases b with
  | none => simp [fracNorm, LowerOk]
  | some b =>
    simp only [fracNorm]
    split
    · rename_i hden
      have hne : b.val ≠ q := fun heq => hq (heq ▸ hden)
      cases he : b.excl <;> simp [LowerOk, he]
      grind
    · rfl

theorem fracNorm_upper_iff (b : Option Bound) {q : Rat} (hq : q.den ≠ 1) :
    UpperOk (fracNorm b) q ↔ UpperOk b q := by
  cases b with
  | none => simp [fracNorm, UpperOk]
  | some b =>
    simp only [fracNorm]
    split
    · rename_i hden
      have hne : b.val ≠ q := fun heq => hq (heq ▸ hden)
      cases he : b.excl <;> simp [UpperOk, he]
      grind
    · rfl

/-- Between any two rationals `a < b`, there is a non-integer rational strictly between them. -/
theorem exists_frac_between {a b : Rat} (h : a < b) : ∃ q : Rat, q.den ≠ 1 ∧ a < q ∧ q < b := by
  let m : Rat := (a + b) / 2
  have ham : a < m := by grind
  have hmb : m < b := by grind
  by_cases hmd : m.den = 1
  · let step : Rat := if (b - m) / 2 < 1 then (b - m) / 2 else 1 / 2
    have hstep_pos : (0 : Rat) < step := by
      dsimp [step]; split <;> grind
    have hstep_lt_one : step < 1 := by
      dsimp [step]; split <;> grind
    have hstep_lt_bm : step < b - m := by
      dsimp [step]; split <;> grind
    refine ⟨m + step, ?_, by grind, by grind⟩
    intro hden
    have hm_int : m = (m.num : Rat) := rat_eq_intCast_of_den_eq_one hmd
    have hms_int : m + step = ((m + step).num : Rat) := rat_eq_intCast_of_den_eq_one hden
    have h1 : (m.num : Rat) < ((m + step).num : Rat) := by rw [← hm_int, ← hms_int]; grind
    have h2 : ((m + step).num : Rat) < ((m.num + 1 : Int) : Rat) := by
      have : ((m.num + 1 : Int) : Rat) = (m.num : Rat) + 1 := by simp [Rat.intCast_add]
      rw [this, ← hm_int, ← hms_int]; grind
    have hi1 : m.num < (m + step).num := Rat.intCast_lt_intCast.mp h1
    have hi2 : (m + step).num < m.num + 1 := Rat.intCast_lt_intCast.mp h2
    omega
  · exact ⟨m, hmd, ham, hmb⟩

/-- Above any rational `a`, there is a non-integer rational strictly above it. -/
theorem exists_frac_above (a : Rat) : ∃ q : Rat, q.den ≠ 1 ∧ a < q := by
  obtain ⟨q, hd, ha, _⟩ := exists_frac_between (show a < a + 1 by grind)
  exact ⟨q, hd, ha⟩

/-- Below any rational `b`, there is a non-integer rational strictly below it. -/
theorem exists_frac_below (b : Rat) : ∃ q : Rat, q.den ≠ 1 ∧ q < b := by
  obtain ⟨q, hd, _, hb⟩ := exists_frac_between (show b - 1 < b by grind)
  exact ⟨q, hd, hb⟩

theorem fracEmpty_iff (lo hi : Option Bound) :
    fracEmpty lo hi = true ↔ ¬ ∃ q : Rat, q.den ≠ 1 ∧ LowerOk lo q ∧ UpperOk hi q := by
  cases lo with
  | none =>
    cases hi with
    | none =>
      simp only [fracEmpty, Bool.false_eq_true, false_iff, Classical.not_not]
      obtain ⟨q, hq, _⟩ := exists_frac_above 0
      exact ⟨q, hq, trivial, trivial⟩
    | some b =>
      simp only [fracEmpty, Bool.false_eq_true, false_iff, Classical.not_not]
      obtain ⟨q, hq, hlt⟩ := exists_frac_below b.val
      refine ⟨q, hq, trivial, ?_⟩
      cases he : b.excl <;> simp [UpperOk, he] <;> grind
  | some a =>
    cases hi with
    | none =>
      simp only [fracEmpty, Bool.false_eq_true, false_iff, Classical.not_not]
      obtain ⟨q, hq, hgt⟩ := exists_frac_above a.val
      refine ⟨q, hq, ?_, trivial⟩
      cases he : a.excl <;> simp [LowerOk, he] <;> grind
    | some b =>
      simp only [fracEmpty, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h ⟨q, hq, hlo, hhi⟩
        cases hae : a.excl <;> cases hbe : b.excl <;>
          simp [LowerOk, UpperOk, hae, hbe] at h hlo hhi <;> grind
      · intro hne
        apply Classical.byContradiction
        intro h
        simp only [not_or, not_and] at h
        obtain ⟨hnlt, heq⟩ := h
        by_cases hlt : a.val < b.val
        · obtain ⟨q, hq, haq, hqb⟩ := exists_frac_between hlt
          apply hne
          refine ⟨q, hq, ?_, ?_⟩
          · cases hae : a.excl <;> simp [LowerOk, hae] <;> grind
          · cases hbe : b.excl <;> simp [UpperOk, hbe] <;> grind
        · have hab : a.val = b.val := by grind
          have hcond := heq hab
          simp only [Bool.not_eq_true] at hcond
          obtain ⟨⟨hae, hbe⟩, hden⟩ := hcond
          exact hne ⟨a.val, hden, by simp [LowerOk, hae], by simp [UpperOk, hbe, hab]⟩

theorem fracSingleton_sound {lo hi : Option Bound} {q0 : Rat}
    (h : fracSingleton lo hi = some q0) :
    ∀ q : Rat, q.den ≠ 1 → LowerOk lo q → UpperOk hi q → q = q0 := by
  unfold fracSingleton at h
  cases lo <;> cases hi <;> simp at h
  rename_i a b
  obtain ⟨⟨⟨⟨hab, hae⟩, hbe⟩, _⟩, rfl⟩ := h
  intro q _ hlo hhi
  simp [LowerOk, UpperOk, hae, hbe, hab] at hlo hhi
  grind

/-! ## Length bounds -/

/-- Whether no natural number satisfies both `lo` and `hi`. -/
def lenEmpty (lo hi : Option Nat) : Bool :=
  match lo, hi with
  | some a, some b => decide (b < a)
  | _, _ => false

/-- `old`'s minimum length implies `new`'s minimum length. -/
def lenLoSub (a b : Option Nat) : Bool :=
  match b with
  | none => true
  | some m => decide (m ≤ a.getD 0)

/-- `old`'s maximum length implies `new`'s maximum length. -/
def lenHiSub (a b : Option Nat) : Bool :=
  match b, a with
  | none, _ => true
  | some _, none => false
  | some m, some n => decide (n ≤ m)

theorem lenEmpty_iff (lo hi : Option Nat) :
    lenEmpty lo hi = true ↔ ¬ ∃ n : Nat, LenOk lo hi n := by
  cases lo with
  | none =>
    cases hi with
    | none => simp [lenEmpty, LenOk]
    | some b =>
      simp only [lenEmpty, Bool.false_eq_true, false_iff, Classical.not_not]
      exact ⟨0, by simp [LenOk]⟩
  | some a =>
    cases hi with
    | none =>
      simp only [lenEmpty, Bool.false_eq_true, false_iff, Classical.not_not]
      exact ⟨a, by simp [LenOk]⟩
    | some b =>
      simp only [lenEmpty, decide_eq_true_eq]
      constructor
      · intro hlt ⟨n, h1, h2⟩
        have := h1 a rfl
        have := h2 b rfl
        omega
      · intro hne
        apply Classical.byContradiction
        intro h
        exact hne ⟨a, by simp [LenOk]; omega⟩

theorem lenSub_sound {a a' b b' : Option Nat} {n : Nat} (hlo : lenLoSub a b = true)
    (hhi : lenHiSub a' b' = true) (h : LenOk a a' n) : LenOk b b' n := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro m hm
    subst hm
    cases a with
    | none => simp [lenLoSub] at hlo; omega
    | some k => simp [lenLoSub] at hlo; have := h1 k rfl; omega
  · intro m hm
    subst hm
    cases a' with
    | none => simp [lenHiSub] at hhi
    | some k => simp [lenHiSub] at hhi; have := h2 k rfl; omega

/-! ## Scalar emptiness and complete scalar subsumption -/

/-- Whether a scalar accepts no JSON values at all. -/
def scalarEmpty (a : Scalar) : Bool :=
  match a.enum with
  | some es => es.all (fun p => !scalarB a p.toJVal)
  | none =>
    !a.types.null &&
    !a.types.bool &&
    (!a.types.int || intEmpty a.lower a.upper) &&
    (!a.types.frac || fracEmpty a.lower a.upper) &&
    (!a.types.str || lenEmpty a.minLength a.maxLength) &&
    (!a.types.arr || lenEmpty a.minItems a.maxItems) &&
    !a.types.obj

/-- Integer kind subsumption (handles `b.enum` via pigeonhole on bounded intervals). -/
def intKindSub (a b : Scalar) : Bool :=
  !a.types.int || intEmpty a.lower a.upper ||
  match b.enum with
  | none =>
    b.types.int &&
    intLoSub (intLo a.lower) (intLo b.lower) &&
    intHiSub (intHi a.upper) (intHi b.upper)
  | some es =>
    match intLo a.lower, intHi a.upper with
    | some l, some h =>
      decide (l ≤ h) &&
      decide ((h - l).toNat < es.length) &&
      (List.range ((h - l).toNat + 1)).all (fun i => scalarB b (.num ((l + (i : Int) : Int) : Rat)))
    | _, _ => false

/-- Fractional kind subsumption (handles singleton intervals and integer-boundary normalization). -/
def fracKindSub (a b : Scalar) : Bool :=
  !a.types.frac || fracEmpty a.lower a.upper ||
  match fracSingleton a.lower a.upper with
  | some q0 => scalarB b (.num q0)
  | none =>
    b.enum.isNone && b.types.frac &&
    lowerSub (fracNorm a.lower) (fracNorm b.lower) &&
    upperSub (fracNorm a.upper) (fracNorm b.upper)

/-- String kind subsumption (handles `maxLength = some 0`, where `""` is the only value). -/
def strKindSub (a b : Scalar) : Bool :=
  !a.types.str || lenEmpty a.minLength a.maxLength ||
  if a.maxLength == some 0 then
    scalarB b (.str "")
  else
    b.enum.isNone && b.types.str &&
    lenLoSub a.minLength b.minLength &&
    lenHiSub a.maxLength b.maxLength

/-- Array kind subsumption. -/
def arrKindSub (a b : Scalar) : Bool :=
  !a.types.arr || lenEmpty a.minItems a.maxItems ||
  (b.enum.isNone && b.types.arr &&
   lenLoSub a.minItems b.minItems &&
   lenHiSub a.maxItems b.maxItems)

/-- Exact (sound, and complete on the decidable fragment) condition for
`∀ v, ScalarAccepts a v → ScalarAccepts b v`. -/
def scalarSub (a b : Scalar) : Bool :=
  match a.enum with
  | some es => es.all (fun p => !scalarB a p.toJVal || scalarB b p.toJVal)
  | none =>
    (!a.types.null || scalarB b .null) &&
    (!a.types.bool || (scalarB b (.bool true) && scalarB b (.bool false))) &&
    intKindSub a b &&
    fracKindSub a b &&
    strKindSub a b &&
    arrKindSub a b &&
    (!a.types.obj || (b.enum.isNone && b.types.obj))

theorem scalarEmpty_iff (a : Scalar) :
    scalarEmpty a = true ↔ ¬ ∃ v, ScalarAccepts a v := by
  unfold scalarEmpty
  cases he : a.enum with
  | some es =>
    simp only [List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, scalarB_iff]
    constructor
    · intro h ⟨v, hv⟩
      obtain ⟨p, hp, rfl⟩ := hv.2.2.2.2 es he
      exact h p hp hv
    · intro hne p hp hv
      exact hne ⟨p.toJVal, hv⟩
  | none =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨hnull, hbool⟩, hint⟩, hfrac⟩, hstr⟩, harr⟩, hobj⟩ ⟨v, hv⟩
      obtain ⟨ht, hn, hs, ha, _⟩ := hv
      cases v with
      | null => simp [JVal.kind, Kinds.allows, hnull] at ht
      | bool b => simp [JVal.kind, Kinds.allows, hbool] at ht
      | num q =>
        by_cases hden : q.den = 1
        · rcases hint with hint | hempty
          · simp [JVal.kind, hden, Kinds.allows, hint] at ht
          · have hne := (intEmpty_iff a.lower a.upper).mp hempty
            have hq := rat_eq_intCast_of_den_eq_one hden
            have ⟨hl, hu⟩ := hn q rfl
            rw [hq] at hl hu
            exact hne ⟨q.num, hl, hu⟩
        · rcases hfrac with hfrac | hempty
          · simp [JVal.kind, hden, Kinds.allows, hfrac] at ht
          · have hne := (fracEmpty_iff a.lower a.upper).mp hempty
            have ⟨hl, hu⟩ := hn q rfl
            exact hne ⟨q, hden, hl, hu⟩
      | str t =>
        rcases hstr with hstr | hempty
        · simp [JVal.kind, Kinds.allows, hstr] at ht
        · exact (lenEmpty_iff a.minLength a.maxLength).mp hempty ⟨t.length, hs t rfl⟩
      | arr xs =>
        rcases harr with harr | hempty
        · simp [JVal.kind, Kinds.allows, harr] at ht
        · exact (lenEmpty_iff a.minItems a.maxItems).mp hempty ⟨xs.length, ha xs rfl⟩
      | obj kvs => simp [JVal.kind, Kinds.allows, hobj] at ht
    · intro hne
      have hnull : a.types.null = false := by
        cases h : a.types.null
        · rfl
        · exfalso; apply hne; refine ⟨.null, ?_⟩
          simp [ScalarAccepts, JVal.kind, Kinds.allows, h, he]
      have hbool : a.types.bool = false := by
        cases h : a.types.bool
        · rfl
        · exfalso; apply hne; refine ⟨.bool true, ?_⟩
          simp [ScalarAccepts, JVal.kind, Kinds.allows, h, he]
      have hint : a.types.int = false ∨ intEmpty a.lower a.upper = true := by
        cases h : a.types.int
        · left; rfl
        · right
          rw [intEmpty_iff]
          rintro ⟨z, hl, hu⟩
          apply hne
          refine ⟨.num (z : Rat), ?_⟩
          simp [ScalarAccepts, JVal.kind, Kinds.allows, h, he, hl, hu]
      have hfrac : a.types.frac = false ∨ fracEmpty a.lower a.upper = true := by
        cases h : a.types.frac
        · left; rfl
        · right
          rw [fracEmpty_iff]
          rintro ⟨q, hq, hl, hu⟩
          apply hne
          refine ⟨.num q, ?_⟩
          simp [ScalarAccepts, JVal.kind, hq, Kinds.allows, h, he, hl, hu]
      have hstr : a.types.str = false ∨ lenEmpty a.minLength a.maxLength = true := by
        cases h : a.types.str
        · left; rfl
        · right
          rw [lenEmpty_iff]
          rintro ⟨n, hlen⟩
          apply hne
          refine ⟨.str (String.ofList (List.replicate n 'a')), ?_⟩
          simp [ScalarAccepts, JVal.kind, Kinds.allows, h, he, hlen]
      have harr : a.types.arr = false ∨ lenEmpty a.minItems a.maxItems = true := by
        cases h : a.types.arr
        · left; rfl
        · right
          rw [lenEmpty_iff]
          rintro ⟨n, hlen⟩
          apply hne
          refine ⟨.arr (List.replicate n .null), ?_⟩
          simp [ScalarAccepts, JVal.kind, Kinds.allows, h, he, hlen]
      have hobj : a.types.obj = false := by
        cases h : a.types.obj
        · rfl
        · exfalso; apply hne; refine ⟨.obj [], ?_⟩
          simp [ScalarAccepts, JVal.kind, Kinds.allows, h, he]
      exact ⟨⟨⟨⟨⟨⟨hnull, hbool⟩, hint⟩, hfrac⟩, hstr⟩, harr⟩, hobj⟩

theorem intKindSub_sound {a b : Scalar} {q : Rat} (h : intKindSub a b = true)
    (hden : q.den = 1) (hv : ScalarAccepts a (.num q)) : ScalarAccepts b (.num q) := by
  have hq : q = (q.num : Rat) := rat_eq_intCast_of_den_eq_one hden
  obtain ⟨ht, hn, _, _, _⟩ := hv
  have hat : a.types.int = true := by simpa [JVal.kind, hden, Kinds.allows] using ht
  obtain ⟨hl, hu⟩ := hn q rfl
  rw [hq] at hl hu ⊢
  unfold intKindSub at h
  simp only [hat, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hempty | h
  · exact absurd ⟨q.num, hl, hu⟩ ((intEmpty_iff a.lower a.upper).mp hempty)
  · cases hbe : b.enum with
    | none =>
      rw [hbe] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hbt, hlo⟩, hhi⟩ := h
      refine ⟨by simpa [JVal.kind, Kinds.allows] using hbt, ?_, by simp, by simp, by simp [hbe]⟩
      rintro q' hq'
      cases hq'
      constructor
      · rw [intLo_iff]
        intro bl hbl
        cases hal : intLo a.lower with
        | none => simp [intLoSub, hal, hbl] at hlo
        | some al =>
          simp [intLoSub, hal, hbl] at hlo
          have := (intLo_iff a.lower q.num).mp hl al hal
          omega
      · rw [intHi_iff]
        intro bh hbh
        cases hah : intHi a.upper with
        | none => simp [intHiSub, hah, hbh] at hhi
        | some ah =>
          simp [intHiSub, hah, hbh] at hhi
          have := (intHi_iff a.upper q.num).mp hu ah hah
          omega
    | some es =>
      rw [hbe] at h
      cases hal : intLo a.lower with
      | none => simp [hal] at h
      | some l =>
        cases hah : intHi a.upper with
        | none => simp [hal, hah] at h
        | some hi =>
          simp only [hal, hah, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range] at h
          obtain ⟨⟨_, _⟩, hall⟩ := h
          have hzl := (intLo_iff a.lower q.num).mp hl l hal
          have hzh := (intHi_iff a.upper q.num).mp hu hi hah
          have hidx : (q.num - l).toNat < (hi - l).toNat + 1 := by omega
          have hsat := hall (q.num - l).toNat hidx
          have heq : l + ((q.num - l).toNat : Int) = q.num := by omega
          rw [heq] at hsat
          exact (scalarB_iff b (.num (q.num : Rat))).mp hsat

theorem fracKindSub_sound {a b : Scalar} {q : Rat} (h : fracKindSub a b = true)
    (hden : q.den ≠ 1) (hv : ScalarAccepts a (.num q)) : ScalarAccepts b (.num q) := by
  obtain ⟨ht, hn, _, _, _⟩ := hv
  have hat : a.types.frac = true := by simpa [JVal.kind, hden, Kinds.allows] using ht
  obtain ⟨hl, hu⟩ := hn q rfl
  unfold fracKindSub at h
  simp only [hat, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hempty | h
  · exact absurd ⟨q, hden, hl, hu⟩ ((fracEmpty_iff a.lower a.upper).mp hempty)
  · cases hsing : fracSingleton a.lower a.upper with
    | some q0 =>
      rw [hsing] at h
      have heq := fracSingleton_sound hsing q hden hl hu
      subst heq
      exact (scalarB_iff b (.num q)).mp h
    | none =>
      rw [hsing] at h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨hbe, hbt⟩, hlo⟩, hhi⟩ := h
      refine ⟨by simpa [JVal.kind, hden, Kinds.allows] using hbt, ?_, by simp, by simp,
        by simp [hbe]⟩
      rintro q' hq'
      cases hq'
      have hl' := (fracNorm_lower_iff a.lower hden).mpr hl
      have hu' := (fracNorm_upper_iff a.upper hden).mpr hu
      exact ⟨(fracNorm_lower_iff b.lower hden).mp (lowerSub_sound hlo hl'),
        (fracNorm_upper_iff b.upper hden).mp (upperSub_sound hhi hu')⟩

theorem strKindSub_sound {a b : Scalar} {t : String} (h : strKindSub a b = true)
    (hv : ScalarAccepts a (.str t)) : ScalarAccepts b (.str t) := by
  obtain ⟨ht, _, hs, _, _⟩ := hv
  have hat : a.types.str = true := by simpa [JVal.kind, Kinds.allows] using ht
  have hlen := hs t rfl
  unfold strKindSub at h
  simp only [hat, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hempty | h
  · exact absurd ⟨t.length, hlen⟩ ((lenEmpty_iff a.minLength a.maxLength).mp hempty)
  · split at h
    · rename_i hmax0
      simp only [beq_iff_eq] at hmax0
      have h0 : t.length = 0 := by have := hlen.2 0 hmax0; omega
      have hte : t = "" := String.length_eq_zero_iff.mp h0
      subst hte
      exact (scalarB_iff b (.str "")).mp h
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨hbe, hbt⟩, hlo⟩, hhi⟩ := h
      refine ⟨by simpa [JVal.kind, Kinds.allows] using hbt, by simp, ?_, by simp, by simp [hbe]⟩
      rintro t' ht'
      cases ht'
      exact lenSub_sound hlo hhi hlen

theorem arrKindSub_sound {a b : Scalar} {xs : List JVal} (h : arrKindSub a b = true)
    (hv : ScalarAccepts a (.arr xs)) : ScalarAccepts b (.arr xs) := by
  obtain ⟨ht, _, _, ha, _⟩ := hv
  have hat : a.types.arr = true := by simpa [JVal.kind, Kinds.allows] using ht
  have hlen := ha xs rfl
  unfold arrKindSub at h
  simp only [hat, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hempty | h
  · exact absurd ⟨xs.length, hlen⟩ ((lenEmpty_iff a.minItems a.maxItems).mp hempty)
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨hbe, hbt⟩, hlo⟩, hhi⟩ := h
    refine ⟨by simpa [JVal.kind, Kinds.allows] using hbt, by simp, by simp, ?_, by simp [hbe]⟩
    rintro xs' hxs'
    cases hxs'
    exact lenSub_sound hlo hhi hlen

theorem scalarSub_sound {a b : Scalar} {v : JVal} (h : scalarSub a b = true)
    (hv : ScalarAccepts a v) : ScalarAccepts b v := by
  unfold scalarSub at h
  cases he : a.enum with
  | some es =>
    rw [he, List.all_eq_true] at h
    obtain ⟨p, hp, rfl⟩ := hv.2.2.2.2 es he
    have := h p hp
    rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, scalarB_iff, scalarB_iff] at this
    rcases this with h' | h'
    · exact absurd hv h'
    · exact h'
  | none =>
    rw [he] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hnull, hbool⟩, hint⟩, hfrac⟩, hstr⟩, harr⟩, hobj⟩ := h
    cases v with
    | null =>
      have hat : a.types.null = true := by simpa [JVal.kind, Kinds.allows] using hv.1
      simp only [hat, Bool.not_true, Bool.false_or] at hnull
      exact (scalarB_iff b .null).mp hnull
    | bool bv =>
      have hat : a.types.bool = true := by simpa [JVal.kind, Kinds.allows] using hv.1
      simp only [hat, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbool
      cases bv
      · exact (scalarB_iff b (.bool false)).mp hbool.2
      · exact (scalarB_iff b (.bool true)).mp hbool.1
    | num q =>
      by_cases hden : q.den = 1
      · exact intKindSub_sound hint hden hv
      · exact fracKindSub_sound hfrac hden hv
    | str t => exact strKindSub_sound hstr hv
    | arr xs => exact arrKindSub_sound harr hv
    | obj kvs =>
      have hat : a.types.obj = true := by simpa [JVal.kind, Kinds.allows] using hv.1
      simp only [hat, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Option.isNone_iff_eq_none] at hobj
      exact ⟨by simpa [JVal.kind, Kinds.allows] using hobj.2, by simp, by simp, by simp,
        by simp [hobj.1]⟩

/-! ## Object emptiness and complete flat schema subsumption -/

/-- The non-object restriction of a scalar. -/
def Scalar.withoutObj (s : Scalar) : Scalar :=
  { s with types := { s.types with obj := false } }

/-- Whether a schema accepts no object values at all. -/
def objEmpty (a : Schema) : Bool :=
  !a.base.types.obj || a.base.enum.isSome || a.required.any (fun k => scalarEmpty (a.propSchema k))

/-- Sufficient and necessary condition for the object part of `Compatible`. -/
def objSub (a b : Schema) : Bool :=
  b.base.types.obj &&
  b.base.enum.isNone &&
  b.required.all (fun k => a.required.contains k) &&
  a.props.all (fun p => scalarSub p.2 (b.propSchema p.1)) &&
  b.props.all (fun p => (a.props.lookup p.1).isSome || scalarSub a.additional p.2) &&
  scalarSub a.additional b.additional

/-- Complete decision procedure for `Compatible a b` on the flat schema model. -/
def subsumes (a b : Schema) : Bool :=
  scalarSub a.base.withoutObj b.base && (objEmpty a || objSub a b)

theorem lookup_mem {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p t ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have hk' : (k == k') = false := by simp [hk]
      simp only [List.lookup, hk'] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem objEmpty_sound {a : Schema} (h : objEmpty a = true) {kvs : List (String × JVal)}
    (ha : Accepts a (.obj kvs)) : False := by
  simp only [objEmpty, Bool.or_eq_true, Bool.not_eq_true', Option.isSome_iff_exists,
    List.any_eq_true] at h
  obtain ⟨hb, hobj⟩ := ha
  rcases h with (hno | ⟨es, hes⟩) | ⟨k, hk, hempty⟩
  · have := hb.1
    simp [JVal.kind, Kinds.allows, hno] at this
  · obtain ⟨p, _, hp⟩ := hb.2.2.2.2 es hes
    cases p <;> simp [Prim.toJVal] at hp
  · obtain ⟨hreq, hprop⟩ := hobj kvs rfl
    obtain ⟨x, hx⟩ := hreq k hk
    exact (scalarEmpty_iff (a.propSchema k)).mp hempty ⟨x, hprop k x hx⟩

theorem objSub_prop {a b : Schema} (h : objSub a b = true) (k : String) {x : JVal}
    (hx : ScalarAccepts (a.propSchema k) x) : ScalarAccepts (b.propSchema k) x := by
  simp only [objSub, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hap⟩, hbp⟩, hadd⟩ := h
  cases ha : a.props.lookup k with
  | some sa =>
    have hs : a.propSchema k = sa := by simp [Schema.propSchema, ha]
    rw [hs] at hx
    exact scalarSub_sound (hap (k, sa) (lookup_mem ha)) hx
  | none =>
    have hs : a.propSchema k = a.additional := by simp [Schema.propSchema, ha]
    rw [hs] at hx
    cases hb : b.props.lookup k with
    | some sb =>
      have hs' : b.propSchema k = sb := by simp [Schema.propSchema, hb]
      rw [hs']
      rcases hbp (k, sb) (lookup_mem hb) with h' | h'
      · simp [ha] at h'
      · exact scalarSub_sound h' hx
    | none =>
      have hs' : b.propSchema k = b.additional := by simp [Schema.propSchema, hb]
      rw [hs']
      exact scalarSub_sound hadd hx

theorem objSub_required {a b : Schema} (h : objSub a b = true) {k : String}
    (hk : k ∈ b.required) : k ∈ a.required := by
  simp only [objSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact h.1.1.1.2 k hk

/-- Soundness of the subsumption test. -/
theorem subsumes_sound {a b : Schema} (h : subsumes a b = true) : Compatible a b := by
  intro v ⟨hbase, hobj⟩
  simp only [subsumes, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hsc, ho⟩ := h
  cases v with
  | obj kvs =>
    rcases ho with hempty | ho
    · exact absurd ⟨hbase, hobj⟩ (objEmpty_sound hempty)
    · obtain ⟨hreq, hprop⟩ := hobj kvs rfl
      have hbt : b.base.types.obj = true := by
        simp only [objSub, Bool.and_eq_true] at ho; exact ho.1.1.1.1.1
      have hbe : b.base.enum = none := by
        simp only [objSub, Bool.and_eq_true, Option.isNone_iff_eq_none] at ho; exact ho.1.1.1.1.2
      refine ⟨⟨by simpa [JVal.kind, Kinds.allows] using hbt, by simp, by simp, by simp,
        by simp [hbe]⟩, ?_⟩
      rintro kvs' h'
      cases h'
      exact ⟨fun k hk => hreq k (objSub_required ho hk),
        fun k x hx => objSub_prop ho k (hprop k x hx)⟩
  | null =>
    have hbase' : ScalarAccepts a.base.withoutObj .null := by
      simpa [ScalarAccepts, Scalar.withoutObj, JVal.kind, Kinds.allows] using hbase
    exact ⟨scalarSub_sound hsc hbase', by simp⟩
  | bool bv =>
    have hbase' : ScalarAccepts a.base.withoutObj (.bool bv) := by
      simpa [ScalarAccepts, Scalar.withoutObj, JVal.kind, Kinds.allows] using hbase
    exact ⟨scalarSub_sound hsc hbase', by simp⟩
  | num q =>
    have hbase' : ScalarAccepts a.base.withoutObj (.num q) := by
      obtain ⟨ht, hn, hs, ha, he⟩ := hbase
      refine ⟨?_, hn, hs, ha, he⟩
      by_cases hd : q.den = 1 <;> simp [JVal.kind, hd, Scalar.withoutObj, Kinds.allows] at ht ⊢ <;> exact ht
    exact ⟨scalarSub_sound hsc hbase', by simp⟩
  | str t =>
    have hbase' : ScalarAccepts a.base.withoutObj (.str t) := by
      simpa [ScalarAccepts, Scalar.withoutObj, JVal.kind, Kinds.allows] using hbase
    exact ⟨scalarSub_sound hsc hbase', by simp⟩
  | arr xs =>
    have hbase' : ScalarAccepts a.base.withoutObj (.arr xs) := by
      simpa [ScalarAccepts, Scalar.withoutObj, JVal.kind, Kinds.allows] using hbase
    exact ⟨scalarSub_sound hsc hbase', by simp⟩

/-! ## Completeness theorems for the decidable fragment -/

/-- Pigeonhole for `Nodup` lists: if every element of `xs` is in `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => by simp
  | x :: xt, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub2 : ∀ y ∈ xt, y ∈ ys.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have ih := nodup_length_le_of_subset xt (ys.erase x) hnd.2 hsub2
    have her : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

/-- Mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xt, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj hinj hnd.2⟩
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hfy⟩ := hm
    exact hnd.1 (hinj y x hfy ▸ hy)

/-- A list of primitives cannot contain all integers in a range of length `es.length + 1`. -/
theorem exists_int_not_in_prims (l : Int) (es : List Prim) :
    ∃ i : Nat, i ≤ es.length ∧ ∀ p ∈ es, p.toJVal ≠ .num ((l + (i : Int) : Int) : Rat) := by
  let nums : List Int := es.filterMap fun p =>
    match p with
    | .num q => if q.den = 1 then some q.num else none
    | _ => none
  have hlen : nums.length ≤ es.length := by
    dsimp [nums]
    induction es with
    | nil => simp
    | cons p t ih =>
      simp only [List.filterMap_cons]
      cases p with
      | num q =>
        by_cases hd : q.den = 1 <;> simp [hd] <;> omega
      | null | bool _ | str _ => simp; omega
  have hex : ∃ i ∈ List.range (es.length + 1), l + (i : Int) ∉ nums := by
    apply Classical.byContradiction
    intro hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    have hsub : ∀ x ∈ (List.range (es.length + 1)).map (fun i : Nat => l + (i : Int)), x ∈ nums := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have hnd : ((List.range (es.length + 1)).map (fun i : Nat => l + (i : Int))).Nodup :=
      nodup_map_of_inj (fun _ _ hij => by omega) List.nodup_range
    have := nodup_length_le_of_subset _ nums hnd hsub
    simp only [List.length_map, List.length_range] at this
    omega
  obtain ⟨i, hi, hnot⟩ := hex
  rw [List.mem_range] at hi
  refine ⟨i, by omega, ?_⟩
  intro p hp heq
  apply hnot
  dsimp [nums]
  rw [List.mem_filterMap]
  refine ⟨p, hp, ?_⟩
  cases p with
  | num q =>
    simp only [Prim.toJVal, JVal.num.injEq] at heq
    subst heq
    rfl
  | null | bool _ | str _ => simp [Prim.toJVal] at heq

/-- Any non-empty, non-singleton fractional interval contains infinitely many non-integer rationals,
so it cannot be contained in any finite `enum`. -/
theorem exists_frac_not_in_prims {lo hi : Option Bound}
    (hne : fracEmpty lo hi = false) (hns : fracSingleton lo hi = none) (es : List Prim) :
    ∃ q : Rat, q.den ≠ 1 ∧ LowerOk lo q ∧ UpperOk hi q ∧ ∀ p ∈ es, p.toJVal ≠ .num q := by
  have hopen : ∃ a b : Rat, a < b ∧ ∀ q : Rat, a < q → q < b → LowerOk lo q ∧ UpperOk hi q := by
    cases lo with
    | none =>
      cases hi with
      | none => exact ⟨0, 1, by grind, fun _ _ _ => ⟨trivial, trivial⟩⟩
      | some b =>
        refine ⟨b.val - 1, b.val, by grind, fun q _ hqb => ⟨trivial, ?_⟩⟩
        cases hbe : b.excl <;> simp [UpperOk, hbe] <;> grind
    | some a =>
      cases hi with
      | none =>
        refine ⟨a.val, a.val + 1, by grind, fun q haq _ => ⟨?_, trivial⟩⟩
        cases hae : a.excl <;> simp [LowerOk, hae] <;> grind
      | some b =>
        have hlt : a.val < b.val := by
          simp only [fracEmpty, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at hne
          simp only [fracSingleton, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            bne_iff_ne] at hns
          apply Classical.byContradiction
          intro hge
          have hab : a.val = b.val := by grind
          rcases hne.2 with hne' | hcond
          · exact hne' hab
          · obtain ⟨⟨hae, hbe⟩, hden⟩ := hcond
            have hden' : b.val.den ≠ 1 := hab ▸ hden
            rw [hab, hae, hbe] at hns
            simp [hden'] at hns
        refine ⟨a.val, b.val, hlt, fun q haq hqb => ⟨?_, ?_⟩⟩
        · cases hae : a.excl <;> simp [LowerOk, hae] <;> grind
        · cases hbe : b.excl <;> simp [UpperOk, hbe] <;> grind
  obtain ⟨a, b, hab, hin⟩ := hopen
  have hbuild : ∀ (n : Nat) (x y : Rat), x < y →
      ∃ qs : List Rat, qs.length = n ∧ qs.Nodup ∧
        ∀ q ∈ qs, q.den ≠ 1 ∧ x < q ∧ q < y := by
    intro n
    induction n with
    | zero => intro x y _; exact ⟨[], rfl, List.nodup_nil, by simp⟩
    | succ k ih =>
      intro x y hxy
      obtain ⟨q0, hq0d, hxq0, hq0y⟩ := exists_frac_between hxy
      obtain ⟨qs, hlen, hnd, hmem⟩ := ih q0 y hq0y
      refine ⟨q0 :: qs, by simp [hlen], ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun hq0m => ?_, hnd⟩
        have := (hmem q0 hq0m).2.1
        grind
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hq0d, hxq0, hq0y⟩
        · obtain ⟨hd, h1, h2⟩ := hmem q hq'
          exact ⟨hd, by grind, h2⟩
  obtain ⟨qs, hlen, hnd, hmem⟩ := hbuild (es.length + 1) a b hab
  let enumNums : List Rat := es.filterMap fun p =>
    match p with | .num q => some q | _ => none
  have helen : enumNums.length ≤ es.length := by
    suffices ∀ xs : List Prim,
        (xs.filterMap fun p => match p with | .num q => some q | _ => none).length ≤ xs.length from
      this es
    intro xs
    induction xs with
    | nil => simp
    | cons p t ih =>
      cases p <;> simp only [List.filterMap_cons, List.length_cons]
      · exact Nat.le_succ_of_le ih
      · exact Nat.le_succ_of_le ih
      · exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih
  have hex : ∃ q ∈ qs, q ∉ enumNums := by
    apply Classical.byContradiction
    intro hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    have := nodup_length_le_of_subset qs enumNums hnd hall
    omega
  obtain ⟨q, hq, hnot⟩ := hex
  obtain ⟨hd, haq, hqb⟩ := hmem q hq
  obtain ⟨hl, hu⟩ := hin q haq hqb
  refine ⟨q, hd, hl, hu, ?_⟩
  intro p hp heq
  apply hnot
  dsimp [enumNums]
  rw [List.mem_filterMap]
  refine ⟨p, hp, ?_⟩
  cases p <;> simp [Prim.toJVal] at heq ⊢
  exact heq

/-- Completeness of `scalarSub` on the decidable fragment (when `b.enum` is `none`, or when
`a` does not accept non-empty strings). -/
theorem scalarSub_complete {a b : Scalar}
    (h : ∀ v, ScalarAccepts a v → ScalarAccepts b v)
    (hstrEnum : a.enum = none → a.types.str = true → lenEmpty a.minLength a.maxLength = false →
      a.maxLength ≠ some 0 → b.enum = none) :
    scalarSub a b = true := by
  unfold scalarSub
  cases hae : a.enum with
  | some es =>
    rw [List.all_eq_true]
    intro p _
    rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, scalarB_iff, scalarB_iff]
    by_cases hv : ScalarAccepts a p.toJVal
    · exact Or.inr (h p.toJVal hv)
    · exact Or.inl hv
  | none =>
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- null
      rw [Bool.or_eq_true, Bool.not_eq_true']
      cases hn : a.types.null
      · left; rfl
      · right
        rw [scalarB_iff]
        exact h .null ⟨by simp [JVal.kind, Kinds.allows, hn], by simp, by simp, by simp,
          by simp [hae]⟩
    · -- bool
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
      cases hb : a.types.bool
      · left; rfl
      · right
        rw [scalarB_iff, scalarB_iff]
        exact ⟨h (.bool true) ⟨by simp [JVal.kind, Kinds.allows, hb], by simp, by simp, by simp,
            by simp [hae]⟩,
          h (.bool false) ⟨by simp [JVal.kind, Kinds.allows, hb], by simp, by simp, by simp,
            by simp [hae]⟩⟩
    · -- int
      unfold intKindSub
      cases hi : a.types.int
      · simp
      · cases hemp : intEmpty a.lower a.upper
        · simp only [Bool.not_true, Bool.false_or]
          have hex : ∃ z : Int, LowerOk a.lower (z : Rat) ∧ UpperOk a.upper (z : Rat) := by
            apply Classical.byContradiction
            intro hne
            have := (intEmpty_iff a.lower a.upper).mpr hne
            simp [hemp] at this
          obtain ⟨z0, hz0l, hz0u⟩ := hex
          have hz0a : ScalarAccepts a (.num (z0 : Rat)) :=
            ⟨by simp [JVal.kind, Kinds.allows, hi], by intro _ h'; cases h'; exact ⟨hz0l, hz0u⟩,
             by simp, by simp, by simp [hae]⟩
          have hz0b := h (.num (z0 : Rat)) hz0a
          cases hbe : b.enum with
          | none =>
            simp only [Bool.and_eq_true]
            refine ⟨⟨by simpa [JVal.kind, Kinds.allows] using hz0b.1, ?_⟩, ?_⟩
            · cases hbl : intLo b.lower with
              | none => simp [intLoSub]
              | some bl =>
                cases hal : intLo a.lower with
                | none =>
                  exfalso
                  let z1 : Int := min (bl - 1) z0
                  have hz1l : LowerOk a.lower (z1 : Rat) := (intLo_iff a.lower z1).mpr (by simp [hal])
                  have hz1u : UpperOk a.upper (z1 : Rat) := by
                    rw [intHi_iff]
                    intro ah hah
                    have := (intHi_iff a.upper z0).mp hz0u ah hah
                    omega
                  have hz1b := h (.num (z1 : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                    by intro _ h'; cases h'; exact ⟨hz1l, hz1u⟩, by simp, by simp, by simp [hae]⟩
                  have := (intLo_iff b.lower z1).mp (hz1b.2.1 (z1 : Rat) rfl).1 bl hbl
                  omega
                | some al =>
                  simp only [intLoSub, decide_eq_true_eq]
                  have hal_ok : LowerOk a.lower (al : Rat) :=
                    (intLo_iff a.lower al).mpr (by intro l' hl'; rw [hal] at hl'; cases hl'; omega)
                  have hau_ok : UpperOk a.upper (al : Rat) := by
                    rw [intHi_iff]
                    intro ah hah
                    have := (intLo_iff a.lower z0).mp hz0l al hal
                    have := (intHi_iff a.upper z0).mp hz0u ah hah
                    omega
                  have halb := h (.num (al : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                    by intro _ h'; cases h'; exact ⟨hal_ok, hau_ok⟩, by simp, by simp, by simp [hae]⟩
                  exact (intLo_iff b.lower al).mp (halb.2.1 (al : Rat) rfl).1 bl hbl
            · cases hbh : intHi b.upper with
              | none => simp [intHiSub]
              | some bh =>
                cases hah : intHi a.upper with
                | none =>
                  exfalso
                  let z1 : Int := max (bh + 1) z0
                  have hz1l : LowerOk a.lower (z1 : Rat) := by
                    rw [intLo_iff]
                    intro al hal
                    have := (intLo_iff a.lower z0).mp hz0l al hal
                    omega
                  have hz1u : UpperOk a.upper (z1 : Rat) := (intHi_iff a.upper z1).mpr (by simp [hah])
                  have hz1b := h (.num (z1 : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                    by intro _ h'; cases h'; exact ⟨hz1l, hz1u⟩, by simp, by simp, by simp [hae]⟩
                  have := (intHi_iff b.upper z1).mp (hz1b.2.1 (z1 : Rat) rfl).2 bh hbh
                  omega
                | some ah =>
                  simp only [intHiSub, decide_eq_true_eq]
                  have hal_ok : LowerOk a.lower (ah : Rat) := by
                    rw [intLo_iff]
                    intro al hal
                    have := (intLo_iff a.lower z0).mp hz0l al hal
                    have := (intHi_iff a.upper z0).mp hz0u ah hah
                    omega
                  have hau_ok : UpperOk a.upper (ah : Rat) :=
                    (intHi_iff a.upper ah).mpr (by intro h' hh'; rw [hah] at hh'; cases hh'; omega)
                  have hahb := h (.num (ah : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                    by intro _ h'; cases h'; exact ⟨hal_ok, hau_ok⟩, by simp, by simp, by simp [hae]⟩
                  exact (intHi_iff b.upper ah).mp (hahb.2.1 (ah : Rat) rfl).2 bh hbh
          | some es =>
            cases hal : intLo a.lower with
            | none =>
              exfalso
              obtain ⟨i, _, hnot⟩ := exists_int_not_in_prims (z0 - (es.length : Int)) es
              let z1 : Int := z0 - (es.length : Int) + (i : Int)
              have hz1l : LowerOk a.lower (z1 : Rat) := (intLo_iff a.lower z1).mpr (by simp [hal])
              have hz1u : UpperOk a.upper (z1 : Rat) := by
                rw [intHi_iff]; intro ah hah
                have := (intHi_iff a.upper z0).mp hz0u ah hah
                omega
              have hz1b := h (.num (z1 : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                by intro _ h'; cases h'; exact ⟨hz1l, hz1u⟩, by simp, by simp, by simp [hae]⟩
              obtain ⟨p, hp, hpeq⟩ := hz1b.2.2.2.2 es hbe
              exact hnot p hp hpeq
            | some l =>
              cases hah : intHi a.upper with
              | none =>
                exfalso
                obtain ⟨i, _, hnot⟩ := exists_int_not_in_prims l es
                let z1 : Int := l + (i : Int)
                have hz1l : LowerOk a.lower (z1 : Rat) :=
                  (intLo_iff a.lower z1).mpr (by intro l' hl'; rw [hal] at hl'; cases hl'; omega)
                have hz1u : UpperOk a.upper (z1 : Rat) := (intHi_iff a.upper z1).mpr (by simp [hah])
                have hz1b := h (.num (z1 : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                  by intro _ h'; cases h'; exact ⟨hz1l, hz1u⟩, by simp, by simp, by simp [hae]⟩
                obtain ⟨p, hp, hpeq⟩ := hz1b.2.2.2.2 es hbe
                exact hnot p hp hpeq
              | some hi' =>
                have hle : l ≤ hi' := by
                  have := (intLo_iff a.lower z0).mp hz0l l hal
                  have := (intHi_iff a.upper z0).mp hz0u hi' hah
                  omega
                have hlt_len : (hi' - l).toNat < es.length := by
                  apply Classical.byContradiction
                  intro hge
                  obtain ⟨i, hi_le, hnot⟩ := exists_int_not_in_prims l es
                  let z1 : Int := l + (i : Int)
                  have hz1l : LowerOk a.lower (z1 : Rat) :=
                    (intLo_iff a.lower z1).mpr (by intro l' hl'; rw [hal] at hl'; cases hl'; omega)
                  have hz1u : UpperOk a.upper (z1 : Rat) :=
                    (intHi_iff a.upper z1).mpr (by intro h' hh'; rw [hah] at hh'; cases hh'; omega)
                  have hz1b := h (.num (z1 : Rat)) ⟨by simp [JVal.kind, Kinds.allows, hi],
                    by intro _ h'; cases h'; exact ⟨hz1l, hz1u⟩, by simp, by simp, by simp [hae]⟩
                  obtain ⟨p, hp, hpeq⟩ := hz1b.2.2.2.2 es hbe
                  exact hnot p hp hpeq
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
                refine ⟨⟨hle, hlt_len⟩, fun i hi_lt => ?_⟩
                rw [scalarB_iff]
                apply h (.num ((l + (i : Int) : Int) : Rat))
                have hk : JVal.kind (JVal.num ((l + (i : Int) : Int) : Rat)) = .int := rfl
                refine ⟨by rw [hk]; exact hi, ?_, by simp, by simp, by simp [hae]⟩
                intro _ h'; cases h'
                exact ⟨(intLo_iff a.lower _).mpr (by intro l' hl'; rw [hal] at hl'; cases hl'; omega),
                  (intHi_iff a.upper _).mpr (by intro h' hh'; rw [hah] at hh'; cases hh'; omega)⟩
        · simp
    · -- frac
      unfold fracKindSub
      cases hf : a.types.frac
      · simp
      · cases hemp : fracEmpty a.lower a.upper
        · simp only [Bool.not_true, Bool.false_or]
          cases hsing : fracSingleton a.lower a.upper with
          | some q0 =>
            rw [scalarB_iff]
            have hq0 : q0.den ≠ 1 ∧ LowerOk a.lower q0 ∧ UpperOk a.upper q0 := by
              unfold fracSingleton at hsing
              cases halo : a.lower <;> cases hahi : a.upper <;> simp [halo, hahi] at hsing
              rename_i al ah
              obtain ⟨⟨⟨⟨heq, hal_e⟩, hah_e⟩, hden⟩, rfl⟩ := hsing
              exact ⟨hden, by simp [LowerOk, hal_e], by simp [UpperOk, hah_e, heq]⟩
            exact h (.num q0) ⟨by simp [JVal.kind, hq0.1, Kinds.allows, hf],
              by intro _ h'; cases h'; exact ⟨hq0.2.1, hq0.2.2⟩, by simp, by simp, by simp [hae]⟩
          | none =>
            have hbe : b.enum = none := by
              cases hbe' : b.enum with
              | none => rfl
              | some es =>
                exfalso
                obtain ⟨q, hqd, hl, hu, hnot⟩ := exists_frac_not_in_prims hemp hsing es
                have hqb := h (.num q) ⟨by simp [JVal.kind, hqd, Kinds.allows, hf],
                  by intro _ h'; cases h'; exact ⟨hl, hu⟩, by simp, by simp, by simp [hae]⟩
                obtain ⟨p, hp, hpeq⟩ := hqb.2.2.2.2 es hbe'
                exact hnot p hp hpeq
            obtain ⟨q0, hq0d, hq0l, hq0u, _⟩ := exists_frac_not_in_prims hemp hsing []
            have hq0b := h (.num q0) ⟨by simp [JVal.kind, hq0d, Kinds.allows, hf],
              by intro _ h'; cases h'; exact ⟨hq0l, hq0u⟩, by simp, by simp, by simp [hae]⟩
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
            refine ⟨⟨⟨hbe, by simpa [JVal.kind, hq0d, Kinds.allows] using hq0b.1⟩, ?_⟩, ?_⟩
            · -- lowerSub (fracNorm a.lower) (fracNorm b.lower)
              cases hbl : b.lower with
              | none => simp [fracNorm, lowerSub]
              | some bl =>
                cases hal : a.lower with
                | none =>
                  exfalso
                  obtain ⟨q1, hq1d, hq1lt⟩ := exists_frac_below (min bl.val q0)
                  have hq1u : UpperOk a.upper q1 := by
                    cases hau : a.upper with
                    | none => trivial
                    | some au =>
                      rw [hau] at hq0u
                      cases he : au.excl <;> simp [UpperOk, he] at hq0u ⊢ <;> grind
                  have hq1b := h (.num q1) ⟨by simp [JVal.kind, hq1d, Kinds.allows, hf],
                    by intro _ h'; cases h'; exact ⟨by simp [hal, LowerOk], hq1u⟩,
                    by simp, by simp, by simp [hae]⟩
                  have hbl1 := (hq1b.2.1 q1 rfl).1
                  rw [hbl] at hbl1
                  cases he : bl.excl <;> simp [LowerOk, he] at hbl1 <;> grind
                | some al =>
                  apply Classical.byContradiction
                  intro hsub
                  simp only [fracNorm, lowerSub, Bool.or_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq, Bool.not_eq_true', not_or, not_and] at hsub
                  have hnot_lt : al.val ≤ bl.val := by
                    have := hsub.1; split at this <;> split at this <;> grind
                  by_cases heq : al.val = bl.val
                  · have hden_al : al.val.den ≠ 1 := by
                      intro hd
                      have hd_bl : bl.val.den = 1 := heq ▸ hd
                      have h2 := hsub.2
                      simp [hd_bl, heq] at h2
                    have hden_bl : bl.val.den ≠ 1 := heq ▸ hden_al
                    have hae_f : al.excl = false := by
                      have h2 := hsub.2
                      cases hx : al.excl
                      · rfl
                      · simp [hden_bl, heq, hx] at h2
                    have hbe_t : bl.excl = true := by
                      have h2 := hsub.2
                      cases hy : bl.excl
                      · simp [hden_bl, heq, hy] at h2
                      · rfl
                    have hau_ok : UpperOk a.upper al.val := by
                      cases hau : a.upper with
                      | none => trivial
                      | some au =>
                        rw [hau] at hq0u
                        rw [hal] at hq0l
                        cases he1 : al.excl <;> cases he2 : au.excl <;>
                          simp [LowerOk, UpperOk, he1, he2] at hq0l hq0u ⊢ <;> grind
                    have hqb := h (.num al.val) ⟨by simp [JVal.kind, hden_al, Kinds.allows, hf],
                      by intro _ h'; cases h'; exact ⟨by simp [hal, LowerOk, hae_f], hau_ok⟩,
                      by simp, by simp, by simp [hae]⟩
                    have hbl1 := (hqb.2.1 al.val rfl).1
                    simp [hbl, LowerOk, hbe_t, heq] at hbl1
                  · have hlt : al.val < bl.val := by grind
                    have hau_gt : ∀ au, a.upper = some au → al.val < au.val := by
                      intro au hau
                      rw [hal, hau] at hemp hsing
                      simp only [fracEmpty, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                        decide_eq_false_iff_not] at hemp
                      simp only [fracSingleton, Bool.and_eq_true, decide_eq_true_eq,
                        Bool.not_eq_true', bne_iff_ne] at hsing
                      apply Classical.byContradiction
                      intro hge
                      have hab : al.val = au.val := by grind
                      rcases hemp.2 with hne' | hcond
                      · exact hne' hab
                      · obtain ⟨⟨h1, h2⟩, h3⟩ := hcond
                        have h3' : au.val.den ≠ 1 := hab ▸ h3
                        rw [hab, h1, h2] at hsing
                        simp [h3'] at hsing
                    let hiBound : Rat := match a.upper with
                      | none => bl.val
                      | some au => min bl.val au.val
                    have hlt_hi : al.val < hiBound := by
                      dsimp [hiBound]
                      cases hau : a.upper with
                      | none => exact hlt
                      | some au => have := hau_gt au hau; grind
                    obtain ⟨q1, hq1d, hq1gt, hq1lt⟩ := exists_frac_between hlt_hi
                    have hq1l : LowerOk a.lower q1 := by
                      rw [hal]; cases he : al.excl <;> simp [LowerOk, he] <;> grind
                    have hq1u : UpperOk a.upper q1 := by
                      cases hau : a.upper with
                      | none => trivial
                      | some au =>
                        dsimp [hiBound] at hq1lt; rw [hau] at hq1lt
                        cases he : au.excl <;> simp [UpperOk, he] <;> grind
                    have hq1b := h (.num q1) ⟨by simp [JVal.kind, hq1d, Kinds.allows, hf],
                      by intro _ h'; cases h'; exact ⟨hq1l, hq1u⟩, by simp, by simp, by simp [hae]⟩
                    have hbl1 := (hq1b.2.1 q1 rfl).1
                    rw [hbl] at hbl1
                    have hq1_lt_bl : q1 < bl.val := by
                      dsimp [hiBound] at hq1lt
                      cases hau : a.upper <;> rw [hau] at hq1lt <;> grind
                    cases he : bl.excl <;> simp [LowerOk, he] at hbl1 <;> grind
            · -- upperSub (fracNorm a.upper) (fracNorm b.upper)
              cases hbu : b.upper with
              | none => simp [fracNorm, upperSub]
              | some bu =>
                cases hau : a.upper with
                | none =>
                  exfalso
                  obtain ⟨q1, hq1d, hq1gt⟩ := exists_frac_above (max bu.val q0)
                  have hq1l : LowerOk a.lower q1 := by
                    cases hal : a.lower with
                    | none => trivial
                    | some al =>
                      rw [hal] at hq0l
                      cases he : al.excl <;> simp [LowerOk, he] at hq0l ⊢ <;> grind
                  have hq1b := h (.num q1) ⟨by simp [JVal.kind, hq1d, Kinds.allows, hf],
                    by intro _ h'; cases h'; exact ⟨hq1l, by simp [hau, UpperOk]⟩,
                    by simp, by simp, by simp [hae]⟩
                  have hbu1 := (hq1b.2.1 q1 rfl).2
                  rw [hbu] at hbu1
                  cases he : bu.excl <;> simp [UpperOk, he] at hbu1 <;> grind
                | some au =>
                  apply Classical.byContradiction
                  intro hsub
                  simp only [fracNorm, upperSub, Bool.or_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq, Bool.not_eq_true', not_or, not_and] at hsub
                  have hnot_lt : bu.val ≤ au.val := by
                    have := hsub.1; split at this <;> split at this <;> grind
                  by_cases heq : au.val = bu.val
                  · have hden_au : au.val.den ≠ 1 := by
                      intro hd
                      have hd_bu : bu.val.den = 1 := heq ▸ hd
                      have h2 := hsub.2
                      simp [hd_bu, heq] at h2
                    have hden_bu : bu.val.den ≠ 1 := heq ▸ hden_au
                    have hae_f : au.excl = false := by
                      have h2 := hsub.2
                      cases hx : au.excl
                      · rfl
                      · simp [hden_bu, heq, hx] at h2
                    have hbe_t : bu.excl = true := by
                      have h2 := hsub.2
                      cases hy : bu.excl
                      · simp [hden_bu, heq, hy] at h2
                      · rfl
                    have hal_ok : LowerOk a.lower au.val := by
                      cases hal : a.lower with
                      | none => trivial
                      | some al =>
                        rw [hal] at hq0l
                        rw [hau] at hq0u
                        cases he1 : al.excl <;> cases he2 : au.excl <;>
                          simp [LowerOk, UpperOk, he1, he2] at hq0l hq0u ⊢ <;> grind
                    have hqb := h (.num au.val) ⟨by simp [JVal.kind, hden_au, Kinds.allows, hf],
                      by intro _ h'; cases h'; exact ⟨hal_ok, by simp [hau, UpperOk, hae_f]⟩,
                      by simp, by simp, by simp [hae]⟩
                    have hbu1 := (hqb.2.1 au.val rfl).2
                    simp [hbu, UpperOk, hbe_t, heq] at hbu1
                  · have hlt : bu.val < au.val := by grind
                    have hal_lt : ∀ al, a.lower = some al → al.val < au.val := by
                      intro al hal
                      rw [hal, hau] at hemp hsing
                      simp only [fracEmpty, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                        decide_eq_false_iff_not] at hemp
                      simp only [fracSingleton, Bool.and_eq_true, decide_eq_true_eq,
                        Bool.not_eq_true', bne_iff_ne] at hsing
                      apply Classical.byContradiction
                      intro hge
                      have hab : al.val = au.val := by grind
                      rcases hemp.2 with hne' | hcond
                      · exact hne' hab
                      · obtain ⟨⟨h1, h2⟩, h3⟩ := hcond
                        have h3' : au.val.den ≠ 1 := hab ▸ h3
                        rw [hab, h1, h2] at hsing
                        simp [h3'] at hsing
                    let loBound : Rat := match a.lower with
                      | none => bu.val
                      | some al => max bu.val al.val
                    have hlt_lo : loBound < au.val := by
                      dsimp [loBound]
                      cases hal : a.lower with
                      | none => exact hlt
                      | some al => have := hal_lt al hal; grind
                    obtain ⟨q1, hq1d, hq1gt, hq1lt⟩ := exists_frac_between hlt_lo
                    have hq1l : LowerOk a.lower q1 := by
                      cases hal : a.lower with
                      | none => trivial
                      | some al =>
                        dsimp [loBound] at hq1gt; rw [hal] at hq1gt
                        cases he : al.excl <;> simp [LowerOk, he] <;> grind
                    have hq1u : UpperOk a.upper q1 := by
                      rw [hau]; cases he : au.excl <;> simp [UpperOk, he] <;> grind
                    have hq1b := h (.num q1) ⟨by simp [JVal.kind, hq1d, Kinds.allows, hf],
                      by intro _ h'; cases h'; exact ⟨hq1l, hq1u⟩, by simp, by simp, by simp [hae]⟩
                    have hbu1 := (hq1b.2.1 q1 rfl).2
                    rw [hbu] at hbu1
                    have hq1_gt_bu : bu.val < q1 := by
                      dsimp [loBound] at hq1gt
                      cases hal : a.lower <;> rw [hal] at hq1gt <;> grind
                    cases he : bu.excl <;> simp [UpperOk, he] at hbu1 <;> grind
        · simp
    · -- str
      unfold strKindSub
      cases hs : a.types.str
      · simp
      · cases hemp : lenEmpty a.minLength a.maxLength
        · simp only [Bool.not_true, Bool.false_or]
          have hex : ∃ n : Nat, LenOk a.minLength a.maxLength n := by
            apply Classical.byContradiction
            intro hne
            have := (lenEmpty_iff a.minLength a.maxLength).mpr hne
            simp [hemp] at this
          obtain ⟨n0, hn0⟩ := hex
          split
          · rename_i hmax0
            simp only [beq_iff_eq] at hmax0
            have h0 : n0 = 0 := by have := hn0.2 0 hmax0; omega
            subst h0
            rw [scalarB_iff]
            exact h (.str "") ⟨by simp [JVal.kind, Kinds.allows, hs], by simp,
              by intro _ h'; cases h'; simpa using hn0, by simp, by simp [hae]⟩
          · rename_i hmax_ne
            simp only [beq_iff_eq] at hmax_ne
            have hbe : b.enum = none := hstrEnum hae hs hemp hmax_ne
            have hn0b := h (.str (String.ofList (List.replicate n0 'a')))
              ⟨by simp [JVal.kind, Kinds.allows, hs], by simp,
               by intro _ h'; cases h'; simpa using hn0, by simp, by simp [hae]⟩
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
            refine ⟨⟨⟨hbe, by simpa [JVal.kind, Kinds.allows] using hn0b.1⟩, ?_⟩, ?_⟩
            · cases hbl : b.minLength with
              | none => simp [lenLoSub]
              | some bm =>
                simp only [lenLoSub, decide_eq_true_eq]
                let nmin := a.minLength.getD 0
                have hmin_ok : LenOk a.minLength a.maxLength nmin := by
                  constructor
                  · intro m hm; simp [nmin, hm]
                  · intro m hm
                    have h1 : nmin ≤ n0 := by
                      cases hal : a.minLength with
                      | none => dsimp [nmin]; rw [hal]; simp
                      | some k => dsimp [nmin]; rw [hal]; exact hn0.1 k hal
                    have h2 := hn0.2 m hm
                    omega
                have hmb := h (.str (String.ofList (List.replicate nmin 'a')))
                  ⟨by simp [JVal.kind, Kinds.allows, hs], by simp,
                   by intro _ h'; cases h'; simpa using hmin_ok, by simp, by simp [hae]⟩
                have := (hmb.2.2.1 _ rfl).1 bm hbl
                simpa using this
            · cases hbh : b.maxLength with
              | none => simp [lenHiSub]
              | some bm =>
                cases hah : a.maxLength with
                | none =>
                  exfalso
                  let n1 := max n0 (bm + 1)
                  have hn1_ok : LenOk a.minLength a.maxLength n1 := by
                    constructor
                    · intro m hm; have := hn0.1 m hm; omega
                    · intro m hm; simp [hah] at hm
                  have hmb := h (.str (String.ofList (List.replicate n1 'a')))
                    ⟨by simp [JVal.kind, Kinds.allows, hs], by simp,
                     by intro _ h'; cases h'; simpa using hn1_ok, by simp, by simp [hae]⟩
                  have := (hmb.2.2.1 _ rfl).2 bm hbh
                  simp [n1] at this
                  omega
                | some am =>
                  simp only [lenHiSub, decide_eq_true_eq]
                  have ham_ok : LenOk a.minLength a.maxLength am := by
                    constructor
                    · intro m hm
                      have := hn0.1 m hm
                      have := hn0.2 am hah
                      omega
                    · intro m hm; rw [hah] at hm; cases hm; omega
                  have hmb := h (.str (String.ofList (List.replicate am 'a')))
                    ⟨by simp [JVal.kind, Kinds.allows, hs], by simp,
                     by intro _ h'; cases h'; simpa using ham_ok, by simp, by simp [hae]⟩
                  have := (hmb.2.2.1 _ rfl).2 bm hbh
                  simpa using this
        · simp
    · -- arr
      unfold arrKindSub
      cases ha : a.types.arr
      · simp
      · cases hemp : lenEmpty a.minItems a.maxItems
        · simp only [Bool.not_true, Bool.false_or]
          have hex : ∃ n : Nat, LenOk a.minItems a.maxItems n := by
            apply Classical.byContradiction
            intro hne
            have := (lenEmpty_iff a.minItems a.maxItems).mpr hne
            simp [hemp] at this
          obtain ⟨n0, hn0⟩ := hex
          have hn0b := h (.arr (List.replicate n0 .null))
            ⟨by simp [JVal.kind, Kinds.allows, ha], by simp, by simp,
             by intro _ h'; cases h'; simpa using hn0, by simp [hae]⟩
          have hbe : b.enum = none := by
            cases hbe' : b.enum with
            | none => rfl
            | some es =>
              exfalso
              obtain ⟨p, _, hp⟩ := hn0b.2.2.2.2 es hbe'
              cases p <;> simp [Prim.toJVal] at hp
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
          refine ⟨⟨⟨hbe, by simpa [JVal.kind, Kinds.allows] using hn0b.1⟩, ?_⟩, ?_⟩
          · cases hbl : b.minItems with
            | none => simp [lenLoSub]
            | some bm =>
              simp only [lenLoSub, decide_eq_true_eq]
              let nmin := a.minItems.getD 0
              have hmin_ok : LenOk a.minItems a.maxItems nmin := by
                constructor
                · intro m hm; simp [nmin, hm]
                · intro m hm
                  have h1 : nmin ≤ n0 := by
                    cases hal : a.minItems with
                    | none => dsimp [nmin]; rw [hal]; simp
                    | some k => dsimp [nmin]; rw [hal]; exact hn0.1 k hal
                  have h2 := hn0.2 m hm
                  omega
              have hmb := h (.arr (List.replicate nmin .null))
                ⟨by simp [JVal.kind, Kinds.allows, ha], by simp, by simp,
                 by intro _ h'; cases h'; simpa using hmin_ok, by simp [hae]⟩
              have := (hmb.2.2.2.1 _ rfl).1 bm hbl
              simpa using this
          · cases hbh : b.maxItems with
            | none => simp [lenHiSub]
            | some bm =>
              cases hah : a.maxItems with
              | none =>
                exfalso
                let n1 := max n0 (bm + 1)
                have hn1_ok : LenOk a.minItems a.maxItems n1 := by
                  constructor
                  · intro m hm; have := hn0.1 m hm; omega
                  · intro m hm; simp [hah] at hm
                have hmb := h (.arr (List.replicate n1 .null))
                  ⟨by simp [JVal.kind, Kinds.allows, ha], by simp, by simp,
                   by intro _ h'; cases h'; simpa using hn1_ok, by simp [hae]⟩
                have := (hmb.2.2.2.1 _ rfl).2 bm hbh
                simp [n1] at this
                omega
              | some am =>
                simp only [lenHiSub, decide_eq_true_eq]
                have ham_ok : LenOk a.minItems a.maxItems am := by
                  constructor
                  · intro m hm
                    have := hn0.1 m hm
                    have := hn0.2 am hah
                    omega
                  · intro m hm; rw [hah] at hm; cases hm; omega
                have hmb := h (.arr (List.replicate am .null))
                  ⟨by simp [JVal.kind, Kinds.allows, ha], by simp, by simp,
                   by intro _ h'; cases h'; simpa using ham_ok, by simp [hae]⟩
                have := (hmb.2.2.2.1 _ rfl).2 bm hbh
                simpa using this
        · simp
    · -- obj
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Option.isNone_iff_eq_none]
      cases ho : a.types.obj
      · left; rfl
      · right
        have hob := h (.obj []) ⟨by simp [JVal.kind, Kinds.allows, ho], by simp, by simp, by simp,
          by simp [hae]⟩
        refine ⟨?_, by simpa [JVal.kind, Kinds.allows] using hob.1⟩
        cases hbe : b.enum with
        | none => rfl
        | some es =>
          obtain ⟨p, _, hp⟩ := hob.2.2.2.2 es hbe
          cases p <;> simp [Prim.toJVal] at hp

end SchemaFits
