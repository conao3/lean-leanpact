import SchemaFits.Subsume

/-!
# The compatibility check

`check old new` returns

* `compatible` only when `subsumes old new` holds, so every value `old`
  accepts is accepted by `new` (`check_compatible_sound`);
* `incompatible w` only when the validator confirms that `old` accepts `w` and
  `new` rejects it (`check_incompatible_sound`);
* `unknown` otherwise. `unknown` makes no claim.

The candidate generator below is a heuristic. It is not trusted: whatever it
produces is re-checked by `validate`, whose agreement with `Accepts` is proved.
-/

namespace SchemaFits

/-- The verdict of a compatibility check. -/
inductive Verdict where
  | compatible
  | incompatible (witness : JVal)
  | unknown
  deriving Repr, Inhabited

/-- Numbers near the given bounds, plus a few fixed probes. -/
def numCandidates (qs : List Rat) : List Rat :=
  [0, 1, -1, 1 / 2, -1 / 2] ++
  qs.flatMap (fun q =>
    [q, q - 1, q + 1, q - 1 / 2, q + 1 / 2, (q.floor : Rat), (q.floor : Rat) + 1,
     (q.ceil : Rat), (q.ceil : Rat) - 1])

/-- The largest length the generator will build (keeps witnesses small). -/
def maxCandidateLength : Nat := 4096

/-- Lengths near the given bounds. -/
def lenCandidates (ns : List Nat) : List Nat :=
  ([0, 1] ++ ns.flatMap (fun n => [n, n + 1, n - 1])).filter (· ≤ maxCandidateLength)

/-- Probe values for value-level keywords of the given scalars. -/
def scalarCandidates (ss : List Scalar) : List JVal :=
  let nums := numCandidates (ss.flatMap (fun s => (s.lower.toList ++ s.upper.toList).map (·.val)))
  let strLens := lenCandidates (ss.flatMap (fun s => s.minLength.toList ++ s.maxLength.toList))
  let arrLens := lenCandidates (ss.flatMap (fun s => s.minItems.toList ++ s.maxItems.toList))
  let enums := ss.flatMap (fun s => (s.enum.getD []).map Prim.toJVal)
  [JVal.null, .bool true, .bool false] ++ enums ++ nums.map JVal.num ++
  strLens.map (fun n => JVal.str (String.ofList (List.replicate n 'a'))) ++
  arrLens.map (fun n => JVal.arr (List.replicate n JVal.null)) ++
  [JVal.obj []]

/-- Set or add a member of an association list. -/
def setMember (kvs : List (String × JVal)) (k : String) (x : JVal) : List (String × JVal) :=
  if kvs.any (fun p => p.1 == k) then kvs.map (fun p => if p.1 == k then (k, x) else p)
  else kvs ++ [(k, x)]

/-- A member name used by neither schema. -/
def freshKey (keys : List String) : String :=
  if keys.contains "extra" then
    "extra" ++ String.ofList (List.replicate (keys.foldl (fun m k => max m k.length) 0) '_')
  else "extra"

/-- Probe objects: a minimal object built from `old`'s required members, and
variants that set one member to a probe value. -/
def objectCandidates (a b : Schema) : List JVal :=
  let named := a.props.map (·.1) ++ b.props.map (·.1) ++ a.required ++ b.required
  let keys := (named ++ [freshKey named]).eraseDups
  let valuesFor (k : String) := scalarCandidates [a.propSchema k, b.propSchema k]
  let base := a.required.eraseDups.mapM (fun k =>
    ((valuesFor k).find? (scalarB (a.propSchema k))).map (fun x => (k, x)))
  match base with
  | none => []
  | some kvs =>
    JVal.obj kvs :: keys.flatMap (fun k => (valuesFor k).map (fun x => JVal.obj (setMember kvs k x)))

/-- All probe values for a pair of schemas. -/
def candidates (a b : Schema) : List JVal :=
  scalarCandidates [a.base, b.base] ++ objectCandidates a b

/-- A value `old` accepts and `new` rejects, according to the validator. -/
def IsWitness (a b : Schema) (w : JVal) : Bool := validate a w && !validate b w

/-- Decide compatibility of `old` and `new`: proved sound in both directions. -/
def check (a b : Schema) : Verdict :=
  if subsumes a b then .compatible
  else
    match (candidates a b).find? (IsWitness a b) with
    | some w => .incompatible w
    | none => .unknown

/-- Soundness of `compatible`: every value the old schema accepts is accepted
by the new schema. -/
theorem check_compatible_sound {old new : Schema} (h : check old new = .compatible) :
    ∀ v, Accepts old v → Accepts new v := by
  unfold check at h
  split at h
  · exact subsumes_sound (by assumption)
  · split at h <;> simp at h

/-- Correctness of counterexamples: a returned witness is accepted by the old
schema and rejected by the new schema. -/
theorem check_incompatible_sound {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : Accepts old w ∧ ¬ Accepts new w := by
  unfold check at h
  split at h
  · simp at h
  · split at h
    · rename_i w' hw
      simp only [Verdict.incompatible.injEq] at h
      subst h
      have := List.find?_some hw
      simp only [IsWitness, Bool.and_eq_true, Bool.not_eq_true'] at this
      refine ⟨(validate_iff _ _).1 this.1, fun hn => ?_⟩
      have := (validate_iff _ _).2 hn
      simp_all
    · simp at h

/-- An `incompatible` verdict refutes compatibility. -/
theorem check_incompatible_not_compatible {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : ¬ Compatible old new := by
  intro hc
  obtain ⟨ho, hn⟩ := check_incompatible_sound h
  exact hn (hc w ho)

/-- The verdict never contradicts the specification: `compatible` implies
`Compatible`, and `incompatible` implies its negation. -/
theorem check_sound (old new : Schema) :
    (check old new = .compatible → Compatible old new) ∧
    (∀ w, check old new = .incompatible w → Accepts old w ∧ ¬ Accepts new w) :=
  ⟨check_compatible_sound, fun _ h => check_incompatible_sound h⟩

end SchemaFits
