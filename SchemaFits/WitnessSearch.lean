import SchemaFits.Validate

/-!
# Bounded witness search helpers

These procedures propose JSON values; they never decide inclusion. All proposals,
including shrinks, must still pass the checker on the *whole* old/new schemas.
-/

namespace SchemaFits.WitnessSearch

/-- Representative characters for literal and character-class partition boundaries.
Sampling (rather than enumerating Unicode) makes negated classes useful too. -/
private def boundaries : Regex → List Char
  | .char c => [c, Char.ofNat (c.toNat + 1)]
  | .charClass _ ranges =>
    (ranges.take 48).flatMap fun (l, h) => [l, h, Char.ofNat (h.toNat + 1)]
  | .alt a b | .seq a b => (boundaries a ++ boundaries b).take 128
  | .star a => boundaries a
  | _ => []

private structure RxNode where
  states : List Regex
  revWord : List Char

/-- Breadth-first exploration of a product of Brzozowski derivatives. Emit a
shortest representative on first visiting each residual with a nullable member.
That includes residuals where one regex accepts and another does not. The
alphabet, residual size, number of states, and depth are explicitly bounded;
exhaustion is not a proof of inclusion. -/
def regexWords (patterns : List Regex) : List String := Id.run do
  let initial := (patterns.take 6).eraseDups
  if initial.isEmpty then return []
  let alphabet := ((['a','A','0',' ','-','_', '!', '\n', '\r', Char.ofNat 0x2028,
                      Char.ofNat 0x2029, Char.ofNat 0] ++ initial.flatMap boundaries).eraseDups).take 96
  let mut seen := [initial]
  let mut queue := #[{ states := initial, revWord := [] : RxNode }]
  let mut out := []
  for idx in [:192] do
    let some node := queue[idx]? | break
    if node.states.any Regex.nullable then out := String.ofList node.revWord.reverse :: out
    if node.revWord.length < 80 && queue.size < 192 then
      for c in alphabet do
        let next := node.states.map (fun r => r.deriv c)
        if !(next.all (· == .empty)) && next.all (fun r => r.size ≤ 1536) &&
            !(seen.contains next) then
          seen := next :: seen
          queue := queue.push ⟨next, c :: node.revWord⟩
          if queue.size ≥ 192 then break
  return out.reverse

/-- Positions sampled when deleting a chunk. At least consider its two ends. -/
private def offsets (last limit : Nat) : List Nat :=
  if limit == 0 then [] else
    (List.range (min (limit - 1) (last + 1)) ++ [last]).eraseDups

/-- Remove a whole list, half, or one element. The order is deterministic. -/
private def deletions (xs : List α) (limit : Nat) : List (List α) :=
  if xs.isEmpty || limit == 0 then [] else
    let n := xs.length
    let sizes := [n, (n+1)/2, 1].eraseDups
    ((sizes.flatMap fun k => (offsets (n-k) (limit / sizes.length + 1)).map
      fun i => xs.take i ++ xs.drop (i+k))).take limit

/-- Deterministic edits: delete fields/elements/code points or reduce a number
towards zero. Every edit strictly decreases structure, string length, or absolute
numeric magnitude. Divide the proposal budget across children before recursion. -/
private def edits : Nat → Nat → JVal → List JVal
  | 0, _, _ => []
  | depth + 1, limit, v => Id.run do
    if limit == 0 then return []
    match v with
    | .num q =>
      let z := if q < 0 then q.ceil else q.floor
      let n := z.natAbs
      let powers := (List.range (min (n.log2 + 1) 20)).reverse
      let towards := powers.map (fun i : Nat =>
        let m : Int := Int.ofNat (n - 2^i)
        Rat.ofInt (if z < 0 then -m else m))
      let proposed := [0, Rat.ofInt z, Rat.ofInt (z.tdiv 2)] ++ towards
      return ((proposed.eraseDups.filter fun r => decide ((if r < 0 then -r else r) < (if q < 0 then -q else q))).take limit).map JVal.num
    | .str s => return (deletions s.toList limit).map (fun cs => .str (String.ofList cs))
    | .arr xs =>
      let fields := offsets (xs.length-1) (min xs.length 12)
      let whole := (deletions xs (limit/2+1)).map JVal.arr
      let tail := fields.flatMap fun i => match xs[i]? with
        | none => []
        | some val => (edits depth ((limit - whole.length) / (max fields.length 1)) val).map
            (fun w => JVal.arr (xs.set i w))
      return (whole ++ tail).take limit
    | .obj kvs =>
      let fields := offsets (kvs.length-1) (min kvs.length 12)
      let whole := (deletions kvs (limit/2+1)).map JVal.obj
      let tail := fields.flatMap fun i => match kvs[i]? with
        | none => []
        | some (k,val) => (edits depth ((limit - whole.length) / (max fields.length 1)) val).map
            (fun w => JVal.obj (kvs.set i (k,w)))
      return (whole ++ tail).take limit
    | _ => return []

/-- Greedy local minimization: first accepted edit, at most 16 passes of 128
proposals, at most 8 levels per edit. Stable ties preserve the incoming value.
This is deliberately not a claim of a global minimum. -/
def minimize (keep : JVal → Bool) (w : JVal) : JVal :=
  loop 16 w
where
  loop : Nat → JVal → JVal
    | 0, v => v
    | k+1, v =>
      match (edits 8 128 v).find? keep with
      | some smaller => loop k smaller
      | none => v

end SchemaFits.WitnessSearch
