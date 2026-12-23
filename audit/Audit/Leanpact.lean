import Leanassay
import Leanpact

open Leanpact

set_option assay.failOnHole true

instance (b : Option Bound) (q : Rat) : Decidable (LowerOk b q) := by
  cases b <;> unfold LowerOk <;> infer_instance

instance (b : Option Bound) (q : Rat) : Decidable (UpperOk b q) := by
  cases b <;> unfold UpperOk <;> infer_instance

instance : Plausible.Shrinkable Rat where
  shrink q := if q == 0 then [] else [0]

-- Sample a compact rational grid so equal-bound edge cases (`x.val = y.val`
-- across all four `excl` pairs) occur frequently alongside `<` and `>`.
instance : Plausible.Arbitrary Rat where
  arbitrary := do
    let num ← Plausible.Gen.choose Nat 0 4 (by decide)
    let den ← Plausible.Gen.choose Nat 1 2 (by decide)
    return (((num.val : Int) - 2 : Rat) / (den.val : Rat))

theorem length_bounds (lo hi : Option Nat) (n : Nat) :
    lenB lo hi n = true ↔ lo.getD 0 ≤ n ∧ n ≤ hi.getD n := by
  rw [lenB_iff]
  cases lo <;> cases hi <;> simp [LenOk]

#assay lenB using length_bounds

set_option assay.samples 300 in
#assay lowerB using lowerB_iff

set_option assay.samples 300 in
#assay upperB using upperB_iff

def lowerSep : Option Bound → Option Bound → Rat
  | none, some b => b.val - 1
  | some a, some b => if a.excl then (a.val + b.val) / 2 else a.val
  | _, none => 0

theorem lowerSub_spec (x y : Option Bound) (q : Rat) :
    (lowerSub x y = true → LowerOk x q → LowerOk y q) ∧
    (lowerSub x y = false → LowerOk x (lowerSep x y) ∧ ¬ LowerOk y (lowerSep x y)) := by
  refine ⟨fun h hx => lowerSub_sound h hx, ?_⟩
  intro h
  match x, y with
  | _, none => simp [lowerSub] at h
  | none, some b =>
    cases hbe : b.excl <;> simp [lowerSep, LowerOk, hbe] <;> grind
  | some a, some b =>
    cases hae : a.excl <;> cases hbe : b.excl <;>
      simp [lowerSub, lowerSep, LowerOk, hae, hbe] at h ⊢ <;> grind

set_option assay.samples 300 in
#assay lowerSub using lowerSub_spec

def upperSep : Option Bound → Option Bound → Rat
  | none, some b => b.val + 1
  | some a, some b => if a.excl then (a.val + b.val) / 2 else a.val
  | _, none => 0

theorem upperSub_spec (x y : Option Bound) (q : Rat) :
    (upperSub x y = true → UpperOk x q → UpperOk y q) ∧
    (upperSub x y = false → UpperOk x (upperSep x y) ∧ ¬ UpperOk y (upperSep x y)) := by
  refine ⟨fun h hx => upperSub_sound h hx, ?_⟩
  intro h
  match x, y with
  | _, none => simp [upperSub] at h
  | none, some b =>
    cases hbe : b.excl <;> simp [upperSep, UpperOk, hbe] <;> grind
  | some a, some b =>
    cases hae : a.excl <;> cases hbe : b.excl <;>
      simp [upperSub, upperSep, UpperOk, hae, hbe] at h ⊢ <;> grind

set_option assay.samples 300 in
#assay upperSub using upperSub_spec

deriving instance DecidableEq for Change

theorem classifyChange_spec (fwd rev : Option Bool) :
    (classifyChange fwd rev = .equivalent ↔ fwd = some true ∧ rev = some true) ∧
    (classifyChange fwd rev = .widened ↔ fwd = some true ∧ rev = some false) ∧
    (classifyChange fwd rev = .narrowed ↔ fwd = some false ∧ rev = some true) ∧
    (classifyChange fwd rev = .incomparable ↔ fwd = some false ∧ rev = some false) ∧
    (classifyChange fwd rev = .different ↔
      (fwd = some false ∧ rev = none) ∨ (fwd = none ∧ rev = some false)) ∧
    (classifyChange fwd rev = .unknown ↔
      (fwd = none ∧ rev = none) ∨
      (fwd = some true ∧ rev = none) ∨
      (fwd = none ∧ rev = some true)) := by
  cases fwd with
  | none =>
    cases rev with
    | none => decide
    | some b => cases b <;> decide
  | some a =>
    cases a <;>
      (cases rev with
       | none => decide
       | some b => cases b <;> decide)

#assay classifyChange using classifyChange_spec

-- Random strings almost never match an HTTP selector. Generate the keys for
-- the sampled status alongside unrelated distractor keys (so non-empty maps
-- with no matching key exercise the `none` branch), in varied order.
theorem response_priority (n : Fin 500) (distractor : Option (Fin 500))
    (distractorClass distractorAfter : Bool) (exactKey familyKey fallback : Bool) :
    let code := 100 + n.val
    let exactName := toString code
    let familyName := toString (code / 100) ++ "XX"
    let extra : List String := match distractor with
      | none => []
      | some d =>
        let other := 100 + d.val
        [if distractorClass then toString (other / 100) ++ "XX" else toString other]
    let core : List String := (if fallback then ["default"] else []) ++
      (if familyKey then [familyName] else []) ++ (if exactKey then [exactName] else [])
    let keys : List String := if distractorAfter then core ++ extra else extra ++ core
    apiResponseSelector keys code = [exactName, familyName, "default"].find? keys.contains := by
  exact apiResponseSelector_priority _ _

-- Plausible caps Fin draws by the sample size. Reach all five HTTP classes.
set_option assay.maxSize 500 in
#assay apiResponseSelector using response_priority
