import Leanassay
import Leanpact

open Leanpact

set_option assay.failOnHole true

theorem length_bounds (lo hi : Option Nat) (n : Nat) :
    lenB lo hi n = true ↔ lo.getD 0 ≤ n ∧ n ≤ hi.getD n := by
  rw [lenB_iff]
  cases lo <;> cases hi <;> simp [LenOk]

#assay lenB using length_bounds

-- Random strings almost never match an HTTP selector. Generate the keys for
-- the sampled status, in reverse priority order, and vary their presence.
theorem response_priority (n : Fin 500) (exactKey familyKey fallback : Bool) :
    let code := 100 + n.val
    let exactName := toString code
    let familyName := toString (code / 100) ++ "XX"
    let keys : List String := (if fallback then ["default"] else []) ++
      (if familyKey then [familyName] else []) ++ (if exactKey then [exactName] else [])
    apiResponseSelector keys code = [exactName, familyName, "default"].find? keys.contains := by
  exact apiResponseSelector_priority _ _

-- Plausible caps Fin draws by the sample size. Reach all five HTTP classes.
set_option assay.maxSize 500 in
#assay apiResponseSelector using response_priority
