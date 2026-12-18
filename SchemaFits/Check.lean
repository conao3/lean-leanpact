import SchemaFits.Subsume

/-!
# The compatibility check

`check old new` returns

* `compatible` only when `subsumes old new` holds, so every value `old`
  accepts is accepted by `new` (`check_compatible_sound`);
* `incompatible w` only when the validator confirms that `old` accepts `w` and
  `new` rejects it (`check_incompatible_sound`), and `w` has unique object keys
  (`check_incompatible_uniqueKeys`);
* `unknown` otherwise. `unknown` makes no claim.

The candidate generator below constructs domain-difference witnesses for each
kind (integers, exact finite decimals in open intervals, strings, arrays,
enums, and objects with fresh keys). It is not trusted: whatever it produces
is re-checked by `validate` and `JVal.uniqueKeys`.
-/

namespace SchemaFits

/-- The verdict of a compatibility check. -/
inductive Verdict where
  | compatible
  | incompatible (witness : JVal)
  | unknown
  deriving Repr, Inhabited

/-- The largest string or array length the generator will build (keeps witnesses small). -/
def maxCandidateLength : Nat := 4096

/-- Maximum decimal precision used when constructing finite-decimal witnesses. -/
def maxDecimalScale : Nat := 1000

/-- Find up to `count` distinct non-integer finite decimals `m / 10^k` strictly
inside `(a, b)`, avoiding `avoid`. Requires `a < b`. -/
def decimalsInOpen (a b : Rat) (avoid : List Rat := []) (count : Nat := 1) : List Rat :=
  if !(a < b) || count == 0 then []
  else
    let rec go (k : Nat) (fuel : Nat) : List Rat :=
      match fuel with
      | 0 => []
      | fuel' + 1 =>
        let scale : Nat := 10 ^ k
        let scaleR : Rat := (scale : Rat)
        let loInt : Int := (a * scaleR).floor + 1
        let hiInt : Int := (b * scaleR).ceil - 1
        if loInt ≤ hiInt then
          let maxTry := min ((hiInt - loInt).toNat + 1) (avoid.length + count + 4)
          let found := (List.range maxTry).filterMap fun (i : Nat) =>
            let m := loInt + (i : Int)
            if m % (scale : Int) == 0 then none
            else
              let q : Rat := (m : Rat) / scaleR
              if a < q && q < b && q.den != 1 && !avoid.contains q then some q
              else none
          if found.length ≥ count then found.take count
          else go (k + 1) fuel'
        else go (k + 1) fuel'
    -- Estimate a starting exponent from the denominator of `b - a`.
    let diff := b - a
    let startK := max 1 (Nat.log2 diff.den / 3)
    go startK (maxDecimalScale + 1)

/-- Open interval endpoints `(lo, hi)` inside which every non-integer rational satisfies
`LowerOk a.lower` and `UpperOk a.upper`, when the fractional domain is non-empty and
non-singleton. -/
def fracOpenInterval (lo hi : Option Bound) : Option (Rat × Rat) :=
  match lo, hi with
  | none, none => some (0, 1)
  | none, some b => some (b.val - 1, b.val)
  | some a, none => some (a.val, a.val + 1)
  | some a, some b => if a.val < b.val then some (a.val, b.val) else none

/-- Construct a string of length `n` with index `idx` (distinct for distinct `idx` when `n ≥ 1`). -/
def indexedString (n : Nat) (idx : Nat) : String :=
  if n == 0 then ""
  else
    let alphabet := "abcdefghijklmnopqrstuvwxyz"
    let rec digits (v : Nat) (fuel : Nat) (acc : List Char) : List Char :=
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
        let c := alphabet.toList.getD (v % 26) 'a'
        digits (v / 26) fuel' (c :: acc)
    let cs := digits idx (min n 16) []
    let pad := if n > cs.length then List.replicate (n - cs.length) 'a' else []
    String.ofList (pad ++ cs)

/-- Construct a sample value accepted by `a`, if one exists within size limits. -/
def scalarSample (a : Scalar) : Option JVal :=
  match a.enum with
  | some es => (es.map Prim.toJVal).find? (scalarB a)
  | none =>
    if a.types.null then some .null
    else if a.types.bool then some (.bool false)
    else if a.types.int && !intEmpty a.lower a.upper then
      let z : Int :=
        match intLo a.lower, intHi a.upper with
        | none, none => 0
        | some l, none => if l ≤ 0 then 0 else l
        | none, some h => if 0 ≤ h then 0 else h
        | some l, some h => if l ≤ 0 && 0 ≤ h then 0 else l
      some (.num (z : Rat))
    else if a.types.frac && !fracEmpty a.lower a.upper then
      match fracSingleton a.lower a.upper with
      | some q => some (.num q)
      | none =>
        match fracOpenInterval a.lower a.upper with
        | some (lo, hi) => (decimalsInOpen lo hi [] 1).head?.map JVal.num
        | none => none
    else if a.types.str && !lenEmpty a.minLength a.maxLength then
      let n := a.minLength.getD 0
      if n ≤ maxCandidateLength then some (.str (String.ofList (List.replicate n 'a')))
      else none
    else if a.types.arr && !lenEmpty a.minItems a.maxItems then
      let n := a.minItems.getD 0
      if n ≤ maxCandidateLength then some (.arr (List.replicate n .null))
      else none
    else if a.types.obj then some (.obj [])
    else none

/-- Constructive domain-difference candidates for `a \ b` on scalar schemas. -/
def scalarDiffCandidates (a b : Scalar) : List JVal :=
  match a.enum with
  | some es => es.map Prim.toJVal
  | none =>
    let bEnumNums : List Rat := (b.enum.getD []).filterMap fun p =>
      match p with | .num q => some q | _ => none
    let nullCands := if a.types.null then [JVal.null] else []
    let boolCands := if a.types.bool then [JVal.bool false, JVal.bool true] else []
    let intCands : List JVal :=
      if a.types.int && !intEmpty a.lower a.upper then
        let al := intLo a.lower
        let ah := intHi a.upper
        let bl := intLo b.lower
        let bh := intHi b.upper
        let basePts : List Int :=
          [0, 1, -1] ++
          al.toList ++ ah.toList ++
          (bl.toList.flatMap fun x => [x - 1, x]) ++
          (bh.toList.flatMap fun x => [x + 1, x])
        let enumAvoidPts : List Int :=
          match b.enum with
          | none => []
          | some es =>
            let start : Int :=
              match al, ah with
              | some l, _ => l
              | none, some h => h - (es.length : Int)
              | none, none => 0
            (List.range (es.length + 1)).map fun (i : Nat) => start + (i : Int)
        (basePts ++ enumAvoidPts).map (fun (z : Int) => JVal.num (z : Rat))
      else []
    let fracCands : List JVal :=
      if a.types.frac && !fracEmpty a.lower a.upper then
        match fracSingleton a.lower a.upper with
        | some q => [JVal.num q]
        | none =>
          let endpoints : List Rat :=
            (match a.lower with
             | some al => if !al.excl && al.val.den != 1 then [al.val] else []
             | none => []) ++
            (match a.upper with
             | some au => if !au.excl && au.val.den != 1 then [au.val] else []
             | none => [])
          let wholePts : List Rat :=
            match fracOpenInterval a.lower a.upper with
            | some (lo, hi) => decimalsInOpen lo hi bEnumNums 1
            | none => []
          let belowB : List Rat :=
            match b.lower with
            | none => []
            | some bl =>
              let lo := match a.lower with
                | none => bl.val - 1
                | some al => al.val
              let hi := match a.upper with
                | none => bl.val
                | some au => min bl.val au.val
              decimalsInOpen lo hi bEnumNums 1
          let aboveB : List Rat :=
            match b.upper with
            | none => []
            | some bu =>
              let lo := match a.lower with
                | none => bu.val
                | some al => max bu.val al.val
              let hi := match a.upper with
                | none => bu.val + 1
                | some au => au.val
              decimalsInOpen lo hi bEnumNums 1
          (endpoints ++ wholePts ++ belowB ++ aboveB).map JVal.num
      else []
    let strCands : List JVal :=
      if a.types.str && !lenEmpty a.minLength a.maxLength then
        let nmin := a.minLength.getD 0
        let lens : List Nat :=
          ([0, 1, nmin] ++ a.maxLength.toList ++
           (b.minLength.toList.flatMap fun m => if m > 0 then [m - 1, m] else [0]) ++
           (b.maxLength.toList.map (· + 1))).filter (· ≤ maxCandidateLength)
        let basic := lens.eraseDups.map fun n => JVal.str (String.ofList (List.replicate n 'a'))
        let enumAvoid :=
          match b.enum with
          | none => []
          | some es =>
            let targetLen := max 1 nmin
            if targetLen ≤ maxCandidateLength &&
                (match a.maxLength with | none => true | some m => targetLen ≤ m) then
              (List.range (es.length + 1)).map fun i => JVal.str (indexedString targetLen i)
            else []
        basic ++ enumAvoid
      else []
    let arrCands : List JVal :=
      if a.types.arr && !lenEmpty a.minItems a.maxItems then
        let nmin := a.minItems.getD 0
        let lens : List Nat :=
          ([0, 1, nmin] ++ a.maxItems.toList ++
           (b.minItems.toList.flatMap fun m => if m > 0 then [m - 1, m] else [0]) ++
           (b.maxItems.toList.map (· + 1))).filter (· ≤ maxCandidateLength)
        lens.eraseDups.map fun n => JVal.arr (List.replicate n .null)
      else []
    let objCands := if a.types.obj then [JVal.obj []] else []
    nullCands ++ boolCands ++ intCands ++ fracCands ++ strCands ++ arrCands ++ objCands

/-- Set or add a member of an association list without duplicating keys. -/
def setMember (kvs : List (String × JVal)) (k : String) (x : JVal) : List (String × JVal) :=
  if kvs.any (fun p => p.1 == k) then kvs.map (fun p => if p.1 == k then (k, x) else p)
  else kvs ++ [(k, x)]

/-- A member name used by neither schema. -/
def freshKey (keys : List String) : String :=
  if keys.contains "extra" then
    "extra" ++ String.ofList (List.replicate (keys.foldl (fun m k => max m k.length) 0) '_')
  else "extra"

/-- Constructive object candidates: a minimal object satisfying `old`'s required members,
plus single-member variants targeting domain differences on every named key and a fresh key. -/
def objectCandidates (a b : Schema) : List JVal :=
  if !a.base.types.obj || a.base.enum.isSome then []
  else
    let named := a.props.map (·.1) ++ b.props.map (·.1) ++ a.required ++ b.required
    let keys := (named ++ [freshKey named]).eraseDups
    let base := a.required.eraseDups.mapM (fun k =>
      (scalarSample (a.propSchema k)).map (fun x => (k, x)))
    match base with
    | none => []
    | some kvs =>
      JVal.obj kvs :: keys.flatMap fun k =>
        (scalarDiffCandidates (a.propSchema k) (b.propSchema k)).map fun x =>
          JVal.obj (setMember kvs k x)

/-- All constructive candidates for a pair of schemas. -/
def candidates (a b : Schema) : List JVal :=
  scalarDiffCandidates a.base b.base ++ objectCandidates a b

/-- A value `old` accepts and `new` rejects, with unique object keys, according to the validator. -/
def IsWitness (a b : Schema) (w : JVal) : Bool :=
  validate a w && !validate b w && w.uniqueKeys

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
      refine ⟨(validate_iff _ _).1 this.1.1, fun hn => ?_⟩
      have := (validate_iff _ _).2 hn
      simp_all
    · simp at h

/-- Every returned counterexample has unique keys in all objects. -/
theorem check_incompatible_uniqueKeys {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : w.uniqueKeys = true := by
  unfold check at h
  split at h
  · simp at h
  · split at h
    · rename_i w' hw
      simp only [Verdict.incompatible.injEq] at h
      subst h
      have := List.find?_some hw
      simp only [IsWitness, Bool.and_eq_true] at this
      exact this.2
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
