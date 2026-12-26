import Leanpact.Minimal
import Leanpact.WitnessSearch

/-!
# Sound compatibility checker with recursive constructive counterexamples

`check a b` either proves `Compatible a b` via `subsumes`, produces a validated
counterexample `w` with unique keys (`Accepts a w ∧ ¬ Accepts b w`), or returns
`unknown`. Both verdicts are backed by machine-checked soundness theorems.
-/

namespace Leanpact

/-- Result of checking whether `old` is backward compatible with `new`. -/
inductive Verdict where
  | compatible
  | incompatible (witness : JVal)
  | unknown
  deriving Repr

/-- Maximum generated string or array length for constructive witnesses. -/
def maxCandidateLength : Nat := 4096

/-- Maximum denominator scale (`10^k`) searched for finite-decimal witnesses. -/
def maxDecimalScale : Nat := 1000

/-- Small base integer candidates. -/
private def baseInts : List Int := [0, 1, -1, 2, -2, 3, -3, 10, -10, 100]

/-- Small base fractional candidates (all finite decimals). -/
private def baseFracs : List Rat :=
  [1/10, 1/2, -1/2, 1/4, 3/2, -3/2, 1/100, -1/100]

/-- Small finite-decimal positive offsets for boundary probing. -/
private def boundaryDeltas : List Rat :=
  [1, 1/2, 1/10, 1/100, 1/1000, 1/10000, 1/100000, 1/1000000]

/-- Search for exact finite decimals `m / 10^k` strictly inside `(a, b)`,
skipping integers and values in `avoid`. -/
def decimalsInOpen (a b : Rat) (avoid : List Rat := []) (count : Nat := 1) : List Rat :=
  if !(a < b) || count == 0 then []
  else go 1 10 []
where
  go (k : Nat) (scale : Nat) (acc : List Rat) : List Rat :=
    if acc.length ≥ count || k > maxDecimalScale then acc
    else
      let s : Rat := (scale : Rat)
      let lo : Int := (a * s).floor + 1
      let hi : Int := (b * s).ceil - 1
      if lo ≤ hi then
        let acc' := pick lo hi s acc (count - acc.length + avoid.length + 4)
        if acc'.length ≥ count then acc'
        else go (k + 1) (scale * 10) acc'
      else
        go (k + 1) (scale * 10) acc
  termination_by maxDecimalScale + 1 - k
  decreasing_by
    all_goals
      simp_wf
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at *
      omega
  pick (cur hi : Int) (s : Rat) (acc : List Rat) : Nat → List Rat
    | 0 => acc
    | fuel + 1 =>
      if cur > hi || acc.length ≥ count then acc
      else
        let q : Rat := (cur : Rat) / s
        let acc' :=
          if q.den ≠ 1 && !(avoid.contains q) && !(acc.contains q) then acc ++ [q]
          else acc
        pick (cur + 1) hi s acc' fuel

/-- Candidate integers satisfying `lo ≤ z ≤ hi` (when present) and avoiding `avoid`. -/
def intsInBounds (lo hi : Option Int) (avoid : List Int := []) (count : Nat := 6) : List Int :=
  let seeds :=
    baseInts ++
    (match lo with | none => [] | some l => [l, l + 1, l + 2]) ++
    (match hi with | none => [] | some h => [h, h - 1, h - 2]) ++
    (match lo, hi with | some l, some h => [(l + h) / 2] | _, _ => [])
  let good (z : Int) : Bool :=
    (match lo with | none => true | some l => decide (l ≤ z)) &&
    (match hi with | none => true | some h => decide (z ≤ h)) &&
    !(avoid.contains z)
  let init := (seeds.filter good).eraseDups
  if init.length ≥ count then init.take count
  else
    let start : Int :=
      match lo, hi with
      | some l, _ => l
      | none, some h => h - (count + avoid.length : Int)
      | none, none => 0
    scan start init (count + avoid.length + 8)
where
  scan (cur : Int) (acc : List Int) : Nat → List Int
    | 0 => acc
    | fuel + 1 =>
      if acc.length ≥ count then acc
      else
        let ok :=
          (match lo with | none => true | some l => decide (l ≤ cur)) &&
          (match hi with | none => true | some h => decide (cur ≤ h)) &&
          !(avoid.contains cur) && !(acc.contains cur)
        scan (cur + 1) (if ok then acc ++ [cur] else acc) fuel

/-- Candidate non-integer finite decimals satisfying `lower` and `upper`, avoiding `avoid`. -/
def fracsInBounds (lower upper : Option Bound) (avoid : List Rat := []) (count : Nat := 4) :
    List Rat :=
  let ok (q : Rat) : Bool :=
    q.den ≠ 1 && lowerB lower q && upperB upper q && !(avoid.contains q)
  let seeds : List Rat :=
    baseFracs ++
    (match lower with
     | none => []
     | some b =>
       let base := if b.excl then [] else [b.val]
       base ++ boundaryDeltas.map (fun d => b.val + d)) ++
    (match upper with
     | none => []
     | some b =>
       let base := if b.excl then [] else [b.val]
       base ++ boundaryDeltas.map (fun d => b.val - d))
  let init := (seeds.filter ok).eraseDups
  if init.length ≥ count then init.take count
  else
    let extra : List Rat :=
      match lower, upper with
      | some l, some u => decimalsInOpen l.val u.val avoid count
      | some l, none => decimalsInOpen l.val (l.val + 1) avoid count
      | none, some u => decimalsInOpen (u.val - 1) u.val avoid count
      | none, none => decimalsInOpen 0 1 avoid count
    (init ++ extra.filter ok).eraseDups.take count

/-- Constructive string candidates with length in `[lo, hi]`, avoiding `avoid`. -/
def stringsInBounds (lo hi : Option Nat) (avoid : List String := []) (count : Nat := 4) :
    List String :=
  let loN := lo.getD 0
  let okLen (n : Nat) : Bool :=
    n ≤ maxCandidateLength && lenB lo hi n
  let lengths :=
    ([0, 1, 2, 3, loN, loN + 1] ++ (match hi with | none => [] | some h => [h, h - 1])).filter okLen
      |>.eraseDups
  let chars := ['a', 'b', 'c', 'd', 'e', 'x', 'y', 'z']
  let base := lengths.flatMap fun n =>
    if n == 0 then [""]
    else chars.map fun c => String.ofList (List.replicate n c)
  let good := (base.filter fun s => !(avoid.contains s)).eraseDups
  if good.length ≥ count then good.take count
  else
    let extra :=
      if okLen (max loN 1) then
        let n := max loN 1
        (List.range (avoid.length + count + 4)).map fun i =>
          let tag := toString i
          if tag.length ≤ n then
            tag ++ String.ofList (List.replicate (n - tag.length) 'a')
          else
            String.ofList (List.replicate n 'a')
      else []
    (good ++ extra.filter fun s => lenB lo hi s.length && !(avoid.contains s)).eraseDups.take count

/-- Constructive array candidates with length in `[lo, hi]` using a given element list. -/
def arraysInBounds (lo hi : Option Nat) (elems : List JVal := [.null, .bool true, .num 0, .str "a"]) :
    List JVal :=
  let loN := lo.getD 0
  let okLen (n : Nat) : Bool := n ≤ maxCandidateLength && lenB lo hi n
  let lengths :=
    ([0, 1, 2, loN, loN + 1] ++ (match hi with | none => [] | some h => [h, h - 1])).filter okLen
      |>.eraseDups
  let elem := elems.headD .null
  lengths.map (fun n => .arr (List.replicate n elem)) ++
    (if okLen 2 then
      match elems with
      | e1 :: e2 :: _ => [.arr [e1, e2]]
      | _ => []
    else [])

/-- Generate a key name not present in `avoid`. -/
def freshKey (avoid : List String) : String :=
  go 0 (avoid.length + 2)
where
  go (n : Nat) : Nat → String
    | 0 => "extra_fallback"
    | fuel + 1 =>
      let k := if n == 0 then "extra" else s!"extra_{n}"
      if avoid.contains k then go (n + 1) fuel else k

/-- Generate `count` distinct key names not present in `avoid`. -/
def freshKeys (avoid : List String) (count : Nat) : List String :=
  go avoid count []
where
  go (used : List String) : Nat → List String → List String
    | 0, acc => acc
    | n + 1, acc =>
      let k := freshKey used
      go (k :: used) n (acc ++ [k])

/-- Set or replace member `k` in an object member list without introducing duplicates. -/
def setMember (kvs : List (String × JVal)) (k : String) (v : JVal) : List (String × JVal) :=
  (k, v) :: kvs.filter (fun p => p.1 != k)

/-- Candidate numbers satisfying `multipleOf` within `[lower, upper]`. -/
def multiplesInBounds (m : Rat) (lower upper : Option Bound) (intOnly : Bool) : List Rat :=
  if !(0 < m) then []
  else
    let loK : Int :=
      match lower with
      | none => -4
      | some b => (b.val / m).floor
    let hiK : Int :=
      match upper with
      | none => loK + 12
      | some b => min ((b.val / m).ceil + 1) (loK + 20)
    let ks : List Int :=
      [0, 1, -1, 2, -2, 3, -3, loK, loK + 1, loK + 2, hiK, hiK - 1] ++
      (List.range 16).map (fun (i : Nat) => loK + Int.ofNat i)
    let vals := ks.eraseDups.map (fun (k : Int) => Rat.ofInt k * m)
    vals.filter fun q =>
      lowerB lower q && upperB upper q && (!intOnly || q.den == 1)

/-- Candidate values for a `Scalar` (ignoring recursive object/array structure). -/
def scalarSamples (s : Scalar) (mult : Option Rat := none) : List JVal :=
  match s.enum with
  | some es => (es.map Prim.toJVal).filter (scalarB s)
  | none =>
    let nulls := if s.types.null then [.null] else []
    let bools := if s.types.bool then [.bool true, .bool false] else []
    let nums :=
      match mult with
      | some m =>
        if s.types.int || s.types.frac then
          let qs := multiplesInBounds m s.lower s.upper (!s.types.frac)
          (qs.map JVal.num).filter (scalarB s)
        else []
      | none =>
        let ints :=
          if s.types.int then
            (intsInBounds (intLo s.lower) (intHi s.upper) [] 4).map (fun z => .num (z : Rat))
          else []
        let fracs :=
          if s.types.frac then
            (fracsInBounds s.lower s.upper [] 3).map JVal.num
          else []
        ints ++ fracs
    let strs :=
      if s.types.str then (stringsInBounds s.minLength s.maxLength [] 3).map JVal.str else []
    let arrs :=
      if s.types.arr then arraysInBounds s.minItems s.maxItems else []
    let objs := if s.types.obj then [.obj []] else []
    (nulls ++ bools ++ nums ++ strs ++ arrs ++ objs).filter (scalarB s)

/-- Scalar values accepted by `a` that witness a difference against `b`. -/
def scalarDiffCandidates (a b : Scalar) (ma mb : Option Rat := none) : List JVal :=
  let avoidNums : List Rat :=
    match b.enum with
    | some es => es.filterMap (fun | .num q => some q | _ => none)
    | none => []
  let avoidInts : List Int :=
    avoidNums.filterMap (fun q => if q.den == 1 then some q.num else none)
  let avoidStrs : List String :=
    match b.enum with
    | some es => es.filterMap (fun | .str t => some t | _ => none)
    | none => []
  let primEnums : List JVal :=
    (match a.enum with | some es => es.map Prim.toJVal | none => []) ++
    (match b.enum with | some es => es.map Prim.toJVal | none => [])
  let nulls : List JVal := if a.types.null then [.null] else []
  let bools : List JVal := if a.types.bool then [.bool true, .bool false] else []
  let mults : List JVal :=
    (match ma with
     | some m => (multiplesInBounds m a.lower a.upper (!a.types.frac)).map JVal.num
     | none => []) ++
    (match mb with
     | some m =>
       if 0 < m then
         let qs := [m / 2, m + 1, m + 1/2, m + 1/10, 1, 1/10]
         qs.map JVal.num
       else []
     | none => [])
  let ints : List JVal :=
    if !a.types.int then []
    else
      let loA := intLo a.lower
      let hiA := intHi a.upper
      let loB := intLo b.lower
      let hiB := intHi b.upper
      let extraHi : List Int :=
        match loB with | some lb => intsInBounds loA (some (minOpt hiA (lb - 1))) avoidInts 2 | none => []
      let extraLo : List Int :=
        match hiB with | some hb => intsInBounds (some (maxOpt loA (hb + 1))) hiA avoidInts 2 | none => []
      let gen := intsInBounds loA hiA avoidInts 4
      ((extraHi ++ extraLo ++ gen).eraseDups).map (fun (z : Int) => .num (Rat.ofInt z))
  let fracs : List JVal :=
    if !a.types.frac then []
    else
      let gen := fracsInBounds a.lower a.upper avoidNums 4
      let belowB :=
        match b.lower with
        | some lb =>
          let u : Bound := ⟨lb.val, !lb.excl⟩
          fracsInBounds a.lower (meetUpperOpt a.upper (some u)) avoidNums 2
        | none => []
      let aboveB :=
        match b.upper with
        | some ub =>
          let l : Bound := ⟨ub.val, !ub.excl⟩
          fracsInBounds (meetLowerOpt a.lower (some l)) a.upper avoidNums 2
        | none => []
      ((gen ++ belowB ++ aboveB).eraseDups).map JVal.num
  let strs : List JVal :=
    if !a.types.str then []
    else
      let base := stringsInBounds a.minLength a.maxLength avoidStrs 4
      let belowB :=
        match b.minLength with
        | some n => if n > 0 then stringsInBounds a.minLength (meetMaxOpt a.maxLength (some (n - 1))) avoidStrs 2 else []
        | none => []
      let aboveB :=
        match b.maxLength with
        | some n => stringsInBounds (meetMinOpt a.minLength (some (n + 1))) a.maxLength avoidStrs 2
        | none => []
      ((base ++ belowB ++ aboveB).eraseDups).map JVal.str
  primEnums ++ nulls ++ bools ++ mults ++ ints ++ fracs ++ strs
where
  minOpt : Option Int → Int → Int
    | none, y => y
    | some x, y => min x y
  maxOpt : Option Int → Int → Int
    | none, y => y
    | some x, y => max x y

/-- Collect a small pool of sample values accepted by `s` (fuel-bounded). -/
def samplePool (fuel : Nat) (s : Schema) : List JVal :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    let raw : List JVal :=
      match s with
      | .allOf xs =>
        let merged := match mergeAtomList xs with | some m => samplePool fuel m | none => []
        let sub := xs.flatMap (samplePool fuel)
        merged ++ sub
      | .anyOf xs => xs.flatMap (samplePool fuel)
      | .oneOf xs => xs.flatMap (samplePool fuel)
      | .not _ =>
        [.null, .bool true, .bool false, .num 0, .num 1, .num (-1), .num (1/2),
         .str "", .str "a", .arr [], .arr [.num 0], .obj []]
      | .cond ifS thenS elseS =>
        samplePool fuel ifS ++
        (match thenS with | some t => samplePool fuel t | none => []) ++
        (match elseS with | some e => samplePool fuel e | none => []) ++
        [.null, .bool true, .num 0, .str "a", .arr [], .obj []]
      | .pattern rx =>
        (rx.sampleStrings 4).map JVal.str ++ [.str "", .str "a", .str "0", .str "!", .null]
      | .patProps pats knownKeys add =>
        let fromPats := pats.flatMap fun (rx, sub) =>
          let ks := (rx.sampleStrings 2).take 2
          let vs := (samplePool fuel sub).take 2
          ks.flatMap fun k => vs.map fun v => JVal.obj [(k, v)]
        let fromAdd :=
          match add with
          | none => []
          | some a =>
            let k := freshKey knownKeys
            ((samplePool fuel a).take 2).map fun v => JVal.obj [(k, v)]
        [.obj []] ++ fromPats ++ fromAdd ++ [.null]
      | .unevalProps inner u =>
        (samplePool fuel inner) ++
        ((samplePool fuel u).take 3).map (fun v => JVal.obj [("__uneval", v)])
      | .unevalItems inner u =>
        (samplePool fuel inner) ++
        ((samplePool fuel u).take 3).map (fun v => JVal.arr [v])
      | .atom base mult enumAny pref items uniq cont props req add minP _maxP pnames depReq depSch =>
        let fromEnum := match enumAny with | some es => es | none => []
        let sc := scalarSamples base mult
        let arrs :=
          if !base.types.arr || base.enum.isSome then []
          else
            let lo := base.minItems.getD 0
            let hi := base.maxItems
            let elemFor (i : Nat) : List JVal :=
              let es := samplePool fuel (atomElemSchema pref items i)
              if es.isEmpty then [.null] else es.take 3
            let buildArr (n : Nat) : List JVal :=
              if n > maxCandidateLength then []
              else
                let buildWith (pickIdx : Nat) : JVal :=
                  .arr ((List.range n).map fun i =>
                    let pool := elemFor i
                    pool[pickIdx % pool.length]?.getD .null)
                let buildDistinct : JVal :=
                  .arr ((List.range n).map fun i =>
                    let pool := elemFor i
                    pool[i % pool.length]?.getD .null)
                [buildWith 0, buildDistinct]
            let contArrs :=
              match cont with
              | none => []
              | some (cs, clo, _) =>
                let cpool := samplePool fuel cs
                match cpool.head? with
                | none => []
                | some cv =>
                  let n := max lo clo
                  if n ≤ maxCandidateLength && lenB base.minItems hi n then
                    [.arr (List.replicate n cv)]
                  else []
            let lens := ([0, 1, 2, lo, pref.length, max lo pref.length] ++
              (match hi with | some h => [h] | none => [])).eraseDups.filter (fun n => lenB base.minItems hi n)
            (lens.flatMap buildArr) ++ contArrs
        let objs :=
          if !base.types.obj || base.enum.isSome then []
          else
            let allReq :=
              let seed := req
              -- close over depReq one step
              let extra := depReq.flatMap fun (k, rs) => if seed.contains k then rs else []
              (seed ++ extra).eraseDups
            let reqMembers : Option (List (String × JVal)) :=
              allReq.foldlM (fun acc k =>
                match (samplePool fuel (atomPropSchema props add k)).head? with
                | some v => some (setMember acc k v)
                | none => none) []
            match reqMembers with
            | none => []
            | some baseM =>
              let baseObj := JVal.obj baseM
              let minN := minP.getD 0
              let padded : List JVal :=
                if baseM.length < minN && minN ≤ maxCandidateLength then
                  let need := minN - baseM.length
                  let availProps := props.filter (fun p => !baseM.any (fun q => q.1 == p.1))
                  let fromProps := availProps.filterMap fun (k, ps) =>
                    (samplePool fuel ps).head?.map (fun v => (k, v))
                  let taken := fromProps.take need
                  let acc1 := taken.foldl (fun acc (k, v) => setMember acc k v) baseM
                  let rem := minN - acc1.length
                  if rem == 0 then [.obj acc1]
                  else
                    match add with
                    | none =>
                      let ks := freshKeys (acc1.map Prod.fst ++ props.map Prod.fst) rem
                      [.obj (ks.foldl (fun acc k => setMember acc k .null) acc1)]
                    | some ad =>
                      match (samplePool fuel ad).head? with
                      | none => []
                      | some av =>
                        let ks := freshKeys (acc1.map Prod.fst ++ props.map Prod.fst) rem
                        [.obj (ks.foldl (fun acc k => setMember acc k av) acc1)]
                else [baseObj]
              let withPname : List JVal :=
                match pnames with
                | none => []
                | some ps =>
                  let keyStrs := (samplePool fuel ps).filterMap (fun | .str k => some k | _ => none)
                  match keyStrs.head? with
                  | none => []
                  | some k =>
                    match (samplePool fuel (atomPropSchema props add k)).head? with
                    | some v => [.obj (setMember baseM k v)]
                    | none => []
              let fromDepSch := depSch.flatMap (fun (_, ds) => samplePool fuel ds)
              padded ++ withPname ++ fromDepSch
        let extraArrUniq :=
          if uniq then
            arrs.filter (fun | .arr xs => allUniqueJsonB xs | _ => true)
          else arrs
        fromEnum ++ sc ++ extraArrUniq ++ objs
    (raw.filter (fun v => validate s v && v.uniqueKeys)).take 24

/-- Constructive candidate witnesses for `Accepts a w ∧ ¬ Accepts b w` (fuel-bounded). -/
def candidatesFuel (fuel : Nat) (a b : Schema) : List JVal :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    let direct := samplePool (min fuel 4) a
    let structured : List JVal :=
      match a, b with
      | .anyOf xs, _ => xs.flatMap (fun x => candidatesFuel fuel x b)
      | .oneOf xs, _ => xs.flatMap (fun x => candidatesFuel fuel x b)
      | .allOf xs, _ =>
        let merged := match mergeAtomList xs with | some m => candidatesFuel fuel m b | none => []
        merged ++ xs.flatMap (fun x => candidatesFuel fuel x b)
      | _, .allOf ys => ys.flatMap (fun y => candidatesFuel fuel a y)
      | _, .anyOf ys => ys.flatMap (fun y => candidatesFuel fuel a y)
      | _, .oneOf ys => ys.flatMap (fun y => candidatesFuel fuel a y)
      | _, .not b' => samplePool (min fuel 4) b'
      | .not _, _ =>
        samplePool (min fuel 4) (.not b) ++
        [.null, .bool true, .bool false, .num 0, .num 1, .num (-1), .num (1/2),
         .str "", .str "a", .arr [], .obj []]
      | .cond ifA thenA elseA, _ =>
        (match thenA with | some t => candidatesFuel fuel t b | none => []) ++
        (match elseA with | some e => candidatesFuel fuel e b | none => []) ++
        candidatesFuel fuel ifA b
      | _, .cond ifB thenB elseB =>
        (match thenB with | some t => candidatesFuel fuel a t | none => []) ++
        (match elseB with | some e => candidatesFuel fuel a e | none => []) ++
        candidatesFuel fuel a ifB
      | .pattern rx1, .pattern rx2 =>
        let s1 := rx1.sampleStrings 4
        let s2 := rx2.sampleStrings 4
        let extra := ["", "a", "b", "0", "1", "A", "_", "!", "@", "ab", "a0", "0a", "a_b", "a@b", "foo", "bar"]
        ((s1 ++ s2 ++ extra).eraseDups).map JVal.str
      | _, .pattern rx2 =>
        let s2 := rx2.sampleStrings 4
        let extra := ["", "a", "b", "0", "1", "A", "_", "!", "@", "ab", "a0", "0a", "a_b", "a@b", "foo", "bar"]
        ((s2 ++ extra).eraseDups).map JVal.str
      | .pattern rx1, _ =>
        ((rx1.sampleStrings 4).eraseDups).map JVal.str ++ [.null, .bool true, .num 0, .arr [], .obj []]
      | .patProps pats1 _ _, .patProps pats2 kk2 add2 =>
        let fromPats2 := pats2.flatMap fun (rx2, s2) =>
          let ks := (rx2.sampleStrings 3).take 3
          let fromPats1 := pats1.flatMap fun (_, s1) =>
            ((candidatesFuel fuel s1 s2).filter (IsWitness s1 s2)).take 3
          let badVals := ((candidatesFuel fuel Schema.top s2).filter (IsWitness Schema.top s2)).take 3
          let fallback := [.null, .bool true, .num 0, .num (1/2), .str "a", .arr [], .obj []]
          ks.flatMap fun k => (fromPats1 ++ badVals ++ fallback).map fun v => JVal.obj [(k, v)]
        let fromAdd2 :=
          match add2 with
          | none => []
          | some a2 =>
            let ks := [freshKey kk2, "extra", "other", "x", "z", "___"]
            let badVals := ((candidatesFuel fuel Schema.top a2).filter (IsWitness Schema.top a2)).take 3
            let fallback := [.null, .bool true, .num 0, .num (1/2), .str "a", .arr [], .obj []]
            ks.flatMap fun k => (badVals ++ fallback).map fun v => JVal.obj [(k, v)]
        [.obj []] ++ fromPats2 ++ fromAdd2
      | _, .patProps pats2 kk2 add2 =>
        let fromPats2 := pats2.flatMap fun (rx2, s2) =>
          let ks := (rx2.sampleStrings 3).take 3
          let badVals := ((candidatesFuel fuel Schema.top s2).filter (IsWitness Schema.top s2)).take 3
          let fallback := [.null, .bool true, .num 0, .num (1/2), .str "a", .arr [], .obj []]
          ks.flatMap fun k => (badVals ++ fallback).map fun v => JVal.obj [(k, v)]
        let fromAdd2 :=
          match add2 with
          | none => []
          | some a2 =>
            let ks := [freshKey kk2, "extra", "other", "x", "z", "___"]
            let badVals := ((candidatesFuel fuel Schema.top a2).filter (IsWitness Schema.top a2)).take 3
            let fallback := [.null, .bool true, .num 0, .num (1/2), .str "a", .arr [], .obj []]
            ks.flatMap fun k => (badVals ++ fallback).map fun v => JVal.obj [(k, v)]
        [.obj []] ++ fromPats2 ++ fromAdd2
      | .patProps pats1 _ _, _ =>
        let fromPats1 := pats1.flatMap fun (rx1, s1) =>
          let ks := (rx1.sampleStrings 3).take 3
          let vs := (samplePool (min fuel 3) s1).take 2
          ks.flatMap fun k => vs.map fun v => JVal.obj [(k, v)]
        [.obj []] ++ fromPats1 ++ [.null, .bool true, .num 0, .str "a", .arr []]
      | .unevalProps inner u, .unevalProps target v =>
        let bad := ((candidatesFuel fuel u v).filter (IsWitness u v)).take 4
        let extended := (samplePool (min fuel 4) inner).flatMap fun
          | .obj kvs =>
            let k := freshKey (kvs.map Prod.fst)
            bad.map fun x => JVal.obj ((k, x) :: kvs)
          | _ => []
        extended ++ candidatesFuel fuel inner (.unevalProps target v)
      | .unevalItems inner u, .unevalItems target v =>
        let bad := ((candidatesFuel fuel u v).filter (IsWitness u v)).take 4
        let extended := (samplePool (min fuel 4) inner).flatMap fun
          | .arr xs => bad.map fun x => JVal.arr (xs ++ [x])
          | _ => []
        extended ++ candidatesFuel fuel inner (.unevalItems target v)
      | .unevalProps inner1 _, b2 =>
        candidatesFuel fuel inner1 b2 ++ samplePool (min fuel 3) inner1
      | a1, .unevalProps inner2 u2 =>
        let baseCands := candidatesFuel fuel a1 inner2 ++ samplePool (min fuel 3) a1
        let badVals := ((candidatesFuel fuel Schema.top u2).filter (IsWitness Schema.top u2)).take 3
        let extraObjs := baseCands.flatMap fun
          | .obj kvs =>
            let fk := freshKey (kvs.map Prod.fst)
            (badVals ++ [JVal.null, JVal.bool true, JVal.num 0, JVal.str "a"]).map fun bv =>
              JVal.obj (kvs ++ [(fk, bv)])
          | _ => []
        baseCands ++ extraObjs
      | .unevalItems inner1 _, b2 =>
        candidatesFuel fuel inner1 b2 ++ samplePool (min fuel 3) inner1
      | a1, .unevalItems inner2 u2 =>
        let baseCands := candidatesFuel fuel a1 inner2 ++ samplePool (min fuel 3) a1
        let badVals := ((candidatesFuel fuel Schema.top u2).filter (IsWitness Schema.top u2)).take 3
        let extraArrs := baseCands.flatMap fun
          | .arr xs =>
            (badVals ++ [JVal.null, JVal.bool true, JVal.num 0, JVal.str "a"]).map fun bv =>
              JVal.arr (xs ++ [bv])
          | _ => []
        baseCands ++ extraArrs
      | .atom b1 m1 e1 p1 i1 u1 _c1 pr1 r1 a1 min1 max1 pn1 dr1 _ds1,
        .atom b2 m2 e2 p2 i2 u2 c2 pr2 r2 a2 _min2 max2 pn2 dr2 ds2 =>
        let scDiff := scalarDiffCandidates b1 b2 m1 m2
        let e1List := match e1 with | some es => es | none => []
        let e2List := match e2 with | some es => es | none => []
        -- Array counterexamples
        let arrDiff : List JVal :=
          if !b1.types.arr || b1.enum.isSome then []
          else
            let lo1 := b1.minItems.getD 0
            let hi1 := b1.maxItems
            let elemSample (i : Nat) : JVal :=
              (samplePool (min fuel 3) (atomElemSchema p1 i1 i)).headD .null
            let makeArrAt (n : Nat) (idx : Nat) (val : JVal) : JVal :=
              .arr ((List.range n).map fun i => if i == idx then val else elemSample i)
            -- Violate prefixItems / items at index idx
            let maxIdx := max (max p1.length p2.length) (min lo1 4) + 1
            let elemViolations := (List.range maxIdx).flatMap fun idx =>
              let s1 := atomElemSchema p1 i1 idx
              let s2 := atomElemSchema p2 i2 idx
              let diffs := ((candidatesFuel fuel s1 s2).filter (IsWitness s1 s2)).take 3
              let n := max lo1 (idx + 1)
              if n ≤ maxCandidateLength && lenB b1.minItems hi1 n then
                diffs.map (makeArrAt n idx)
              else []
            -- Violate uniqueItems (duplicate two identical elements)
            let uniqViolations :=
              if u2 && !u1 then
                let n := max lo1 2
                if n ≤ maxCandidateLength && lenB b1.minItems hi1 n then
                  let e0 := elemSample 0
                  [.arr (List.replicate n e0)]
                else []
              else []
            -- Violate length bounds (minItems / maxItems)
            let lenViolations :=
              let lens :=
                (match b2.minItems with | some m => if m > 0 then [m - 1] else [] | none => []) ++
                (match b2.maxItems with | some m => [m + 1] | none => [])
              (lens.filter (fun n => n ≤ maxCandidateLength && lenB b1.minItems hi1 n)).map fun n =>
                .arr ((List.range n).map elemSample)
            -- Violate contains
            let contViolations :=
              match c2 with
              | none => []
              | some (bc, _, bhi) =>
                let s1i := i1.getD Schema.top
                let nonMatches := ((candidatesFuel fuel s1i bc).filter (IsWitness s1i bc)).take 2
                let matched := (samplePool (min fuel 3) bc).take 2
                let n0 := max lo1 1
                let tooFew :=
                  if n0 ≤ maxCandidateLength && lenB b1.minItems hi1 n0 then
                    nonMatches.map (fun v => .arr (List.replicate n0 v))
                  else []
                let tooMany :=
                  match bhi with
                  | none => []
                  | some hi =>
                    let n1 := max lo1 (hi + 1)
                    if n1 ≤ maxCandidateLength && lenB b1.minItems hi1 n1 then
                      matched.map (fun v => .arr (List.replicate n1 v))
                    else []
                tooFew ++ tooMany
            elemViolations ++ uniqViolations ++ lenViolations ++ contViolations
        -- Object counterexamples
        let objDiff : List JVal :=
          if !b1.types.obj || b1.enum.isSome then []
          else
            let allReq1 :=
              let extra := dr1.flatMap fun (k, rs) => if r1.contains k then rs else []
              (r1 ++ extra).eraseDups
            let baseObj? : Option (List (String × JVal)) :=
              allReq1.foldlM (fun acc k =>
                match (samplePool (min fuel 3) (atomPropSchema pr1 a1 k)).head? with
                | some v => some (setMember acc k v)
                | none => none) []
            match baseObj? with
            | none => []
            | some baseM =>
              let knownKeys := (pr1.map Prod.fst ++ pr2.map Prod.fst ++ r1 ++ r2).eraseDups
              -- Violate a property schema (existing or newly added)
              let propViolations := knownKeys.flatMap fun k =>
                let s1 := atomPropSchema pr1 a1 k
                let s2 := atomPropSchema pr2 a2 k
                (((candidatesFuel fuel s1 s2).filter (IsWitness s1 s2)).take 3).map
                  (fun v => .obj (setMember baseM k v))
              -- Violate additionalProperties with a fresh key
              let extraKey := freshKey (knownKeys ++ baseM.map Prod.fst)
              let addViolations :=
                let s1 := a1.getD Schema.top
                let s2 := a2.getD Schema.top
                (((candidatesFuel fuel s1 s2).filter (IsWitness s1 s2)).take 3).map
                  (fun v => .obj (setMember baseM extraKey v))
              -- Violate minProperties / maxProperties
              let propCountViolations :=
                let maxTarget := match max2 with | some m => [m + 1] | none => []
                let extraVal := (samplePool (min fuel 3) (a1.getD Schema.top)).headD .null
                maxTarget.filterMap fun target =>
                  if target ≤ maxCandidateLength && lenB min1 max1 target && target > baseM.length then
                    let need := target - baseM.length
                    let ks := freshKeys (knownKeys ++ baseM.map Prod.fst) need
                    some (.obj (ks.foldl (fun acc k => setMember acc k extraVal) baseM))
                  else none
              -- Violate propertyNames
              let pnameViolations :=
                match pn2 with
                | none => []
                | some bp =>
                  let s1 := pn1.getD (Schema.mkAtom { types := { Kinds.none with str := true } })
                  let badKeys := (((candidatesFuel fuel s1 bp).filter (IsWitness s1 bp)).take 3).filterMap
                    (fun | .str k => some k | _ => none)
                  badKeys.filterMap fun k =>
                    (samplePool (min fuel 3) (atomPropSchema pr1 a1 k)).head?.map fun v =>
                      .obj (setMember baseM k v)
              -- Violate dependentRequired / dependentSchemas (satisfying dr1's own dependencies for k)
              let depViolations :=
                let drKeys := dr2.map Prod.fst ++ ds2.map Prod.fst
                drKeys.eraseDups.filterMap fun k =>
                  (samplePool (min fuel 3) (atomPropSchema pr1 a1 k)).head?.map fun v =>
                    let m1 := setMember baseM k v
                    let need1 := (dr1.lookup k).getD []
                    let m2 := need1.foldl (fun acc r =>
                      if acc.any (fun p => p.1 == r) then acc
                      else
                        match (samplePool (min fuel 3) (atomPropSchema pr1 a1 r)).head? with
                        | some rv => setMember acc r rv
                        | none => acc) m1
                    .obj m2
              [.obj baseM] ++ propViolations ++ addViolations ++ propCountViolations ++
                pnameViolations ++ depViolations
        scDiff ++ e1List ++ e2List ++ arrDiff ++ objDiff
    direct ++ structured

/-- Constructive candidate generator for `check`. -/
def candidates (a b : Schema) : List JVal :=
  candidatesFuel 5 a b


/-- The leaves at the current instance location, ignoring Boolean polarity.
These are *hints*, not an alternate interpretation of the schema. Visit at
most 64 nodes on a shared worklist so nested compositions cannot fan out
exponentially. Do not descend through object or array boundaries here. -/
private def searchLeaves (start : List Schema) : List Schema := go 64 start []
where
  go : Nat → List Schema → List Schema → List Schema
    | 0, _, acc | _, [], acc => acc.reverse
    | n+1, s::ss, acc =>
      match s with
      | .allOf xs | .anyOf xs | .oneOf xs => go n (xs.take 32 ++ ss) acc
      | .not x => go n (x::ss) acc
      | .cond i t e => go n (i :: t.toList ++ e.toList ++ ss) acc
      | .unevalProps i _ | .unevalItems i _ => go n (i::ss) acc
      | x => go n ss (x::acc)

/-- Remove duplicate proposals with JSON equality; retain stable order. -/
private def takeDistinct (n : Nat) (xs : List JVal) : List JVal := Id.run do
  let mut acc : List JVal := []
  for x in xs do
    if acc.length ≥ n then break
    if !acc.any (fun y => x.jsonEqB y) then acc := x :: acc
  return acc.reverse

/-- Probe both sides of every numeric boundary, including boundaries hidden
under Boolean operators. The integer just above a fractional bound is not
necessarily the same as the bound plus one. -/
private def boundValues (s : Scalar) : List JVal :=
  ((s.lower.toList ++ s.upper.toList).flatMap fun b =>
    [b.val, Rat.ofInt b.val.ceil, Rat.ofInt b.val.floor, b.val+1, b.val-1,
     Rat.ofInt (b.val.floor+1), Rat.ofInt (b.val.ceil-1)]).map JVal.num

/-- Build candidates from guard and branch constraints *together*. Property
names and values are gathered at the same path across old and new, so a guard
can supply an optional or required property's value even when it is not a
difference on its own. A beam of partial objects joins up to eight sibling
keys. Limit depth/width, and keep a small independent seed for every branch. -/
private def guidedPool : Nat → Nat → List Schema → List JVal
  | 0, _, _ => [.null, .num 0, .str "", .obj [], .arr []]
  | fuel+1, budget, schemas => Id.run do
    if budget == 0 || schemas.isEmpty then return [.null, .num 0, .str "", .obj [], .arr []]
    let leaves := searchLeaves schemas
    let mut atoms := []
    let mut patterns := []
    let mut fields : List (String × Schema) := []
    let mut requiredKeys := []
    let mut bounds := []
    let mut enums := []
    let mut elemSchemas := []
    for s in leaves do
      match s with
      | .pattern r => patterns := r :: patterns
      | .atom sc _ es pre items _ _ props req _ _ _ _ _ _ =>
        atoms := s :: atoms
        bounds := bounds ++ boundValues sc
        enums := enums ++ (es.getD []).take 24 ++ ((sc.enum.getD []).take 24).map Prim.toJVal
        fields := fields ++ props.take 12
        requiredKeys := requiredKeys ++ req.take 12
        elemSchemas := elemSchemas ++ pre.take 4 ++ items.toList
      | _ => pure ()
    let strings := (WitnessSearch.regexWords patterns.reverse).map JVal.str
    let seeds := atoms.reverse.flatMap fun s => (samplePool 3 s).take 12
    let keys := (fields.map Prod.fst ++ requiredKeys).eraseDups.take 8
    -- Divide the remaining node budget among sibling locations.
    let childBudget := (budget - 1) / max 1 (keys.length + (if elemSchemas.isEmpty then 0 else 1))
    let mut objectCands := []
    if !keys.isEmpty then
      let bases := seeds.filterMap fun | .obj kvs => some kvs | _ => none
      let mut beam := [[]]
      for key in keys do
        let subs := (fields.filterMap fun (k,s) => if k == key then some s else none).take 12
        let pool := guidedPool fuel childBudget subs
        -- Reserve slots for values that distinguish old from new field schemas,
        -- even when they sit beneath another layer of objects.
        let targeted := match subs with
          | [] => []
          | first :: rest => pool.filter fun v =>
            validate first v && rest.any (fun sub => !validate sub v)
        let vals := takeDistinct 16 (targeted.take 6 ++ pool)
        let prev := ((bases.take 8) ++ beam).take 40
        let joined := prev.flatMap fun kvs =>
          vals.map fun v => setMember kvs key v
        objectCands := objectCands ++ (joined.take 160).map JVal.obj
        -- Preserve missing keys as an option. Keep some multi-key combinations
        -- even when many alternatives at an earlier key are possible.
        beam := (joined.take 24 ++ beam.take 8)
    let arrays := if elemSchemas.isEmpty then [] else
      ((guidedPool fuel childBudget (elemSchemas.take 12)).take 24).map fun e => JVal.arr [e]
    return takeDistinct 480 (enums ++ bounds ++ strings ++
      [.null, .num 0, .str "", .bool false, .arr [], .obj []] ++ seeds ++ objectCands ++ arrays)

/-- Find a candidate. Keep the original constructive generators and their
ordering first; run the bounded Boolean/derivative search only on a miss. -/
private def initialWitness (a b : Schema) : Option JVal :=
  match (candidates a b).find? (IsWitness a b) with
  | some w => some w
  | none => (guidedPool 4 64 [a,b]).find? (IsWitness a b)

/-- Revalidate the complete minimized instance. Neither the shape of a
candidate nor the shrinker's correctness is trusted by the proof. -/
private def checkedWitness (a b : Schema) : Option JVal := do
  let w ← initialWitness a b
  [WitnessSearch.minimize (IsWitness a b) w, w].find? (IsWitness a b)

/-- Sound compatibility checker. The exact path classifies the whole language.
On general inputs, failed search remains explicitly inconclusive. -/
def check (a b : Schema) : Verdict :=
  if exactDomain a b then
    if a.structuralEq b then .compatible
    else
      match exactMinimum? a b with
      | none => .compatible
      | some w => if IsWitness a b w then .incompatible w else .unknown
  else if subsumes a b then .compatible
  else
    match checkedWitness a b with
    | some w => .incompatible w
    | none => .unknown

theorem check_compatible_sound {a b : Schema} (h : check a b = .compatible) :
    Compatible a b := by
  unfold check at h
  split at h
  · split at h
    · exact structuralEq_sound ‹_›
    · split at h
      · exact (exactMinimum_none_iff ‹_›).mp ‹_›
      · split at h <;> contradiction
  · split at h
    · exact subsumes_sound ‹_›
    · cases hfind : checkedWitness a b <;> simp [hfind] at h

/-- The final value, not merely the generator's original proposal, passes
all three executable witness gates. -/
theorem check_incompatible_isWitness {a b : Schema} {w : JVal}
    (h : check a b = .incompatible w) : IsWitness a b w = true := by
  unfold check at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · cases h; assumption
        · contradiction
  · split at h
    · contradiction
    · unfold checkedWitness at h
      cases hi : initialWitness a b with
      | none => simp [hi] at h
      | some v =>
        simp [hi] at h
        cases hf : [WitnessSearch.minimize (IsWitness a b) v, v].find? (IsWitness a b) with
        | none => simp [hf] at h
        | some u =>
          simp [hf] at h
          cases h
          exact List.find?_some hf

/-- With a well-formed finite cover or an integer partition, search cannot
run out of candidates. This is a theorem about the actual checker. -/
theorem check_exact_decisive {a b : Schema} (hex : exactDomain a b = true)
    (hk : WellFormedCover a) : check a b ≠ .unknown := by
  unfold check
  simp only [hex, ↓reduceIte]
  split
  · simp
  · cases h : exactMinimum? a b with
    | none => simp
    | some w =>
      have hcert := (minimalWitnessB_iff hex).mpr ⟨exactMinimum_minimal h, exactMinimum_uniqueKeys hk h⟩
      have hw := (Bool.and_eq_true_iff.mp hcert).1
      simp [hw]

private theorem check_incompatible_exact {a b : Schema} {w : JVal}
    (hex : exactDomain a b = true) (h : check a b = .incompatible w) :
    exactMinimum? a b = some w := by
  unfold check at h
  simp only [hex, ↓reduceIte] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · cases h; assumption
      · contradiction

/-- Optimality is quantified over all separating values, not just generated
candidates or the finite list of representatives. -/
theorem check_incompatible_minimal {a b : Schema} {w : JVal}
    (hex : exactDomain a b = true) (h : check a b = .incompatible w) :
    MinimalWitness a b w := exactMinimum_minimal (check_incompatible_exact hex h)

/-- Even when a finite cover is also available, an integer witness is
closest to zero among all separating instances. -/
theorem check_integer_minimum {a b : Schema} {w : JVal}
    (hi : integerFragment a b = true) (h : check a b = .incompatible w) :
    ∃ n : Int, w = .num (n : Rat) ∧ ∀ v, Accepts a v → ¬ Accepts b v →
      ∃ z : Int, v = .num (z : Rat) ∧ n.natAbs ≤ z.natAbs := by
  have he := check_incompatible_exact (by simp [exactDomain, hi]) h
  simp only [exactMinimum?, hi, ↓reduceIte] at he
  obtain ⟨n, hn, _, _, hm⟩ := integerWitness_minimal he
  exact ⟨n, hn, hm⟩

/-- If serialization preserves JSON equality and produces unique object
keys, the re-parsed witness passes the minimality certificate. Parsing and
printing remain outside this theorem. -/
theorem check_roundtrip_minimality {a b : Schema} {w v : JVal}
    (hex : exactDomain a b = true) (h : check a b = .incompatible w)
    (heq : JVal.jsonEq w v) (hk : v.uniqueKeys = true) :
    minimalWitnessB a b v = true := by
  obtain ⟨ha, hb, hm⟩ := check_incompatible_minimal hex h
  refine (minimalWitnessB_iff hex).mpr ⟨⟨(Accepts_jsonEq heq).mp ha,
    fun hv => hb ((Accepts_jsonEq heq).mpr hv), ?_⟩, hk⟩
  rw [← witnessCost_jsonEq heq]
  exact hm

theorem check_incompatible_sound {a b : Schema} {w : JVal}
    (h : check a b = .incompatible w) : Accepts a w ∧ ¬ Accepts b w := by
  have hw := check_incompatible_isWitness h
  simp only [IsWitness, Bool.and_eq_true, Bool.not_eq_true'] at hw
  refine ⟨(validate_iff a w).1 hw.1.1, fun hb => ?_⟩
  have := (validate_iff b w).2 hb
  rw [hw.1.2] at this
  cases this

theorem check_incompatible_uniqueKeys {a b : Schema} {w : JVal}
    (h : check a b = .incompatible w) : w.uniqueKeys = true := by
  have hw := check_incompatible_isWitness h
  simp only [IsWitness, Bool.and_eq_true] at hw
  exact hw.2

/-- On the exact domain, every true inclusion is reported by the checker. -/
theorem check_exact_compatible_iff {a b : Schema} (hex : exactDomain a b = true) :
    check a b = .compatible ↔ Compatible a b := by
  refine ⟨check_compatible_sound, fun hc => ?_⟩
  simp [check, hex, (exactMinimum_none_iff hex).mpr hc]

/-- Every failing inclusion on this domain yields a globally minimal witness.
Malformed association lists are excluded solely by the finite-cover premise. -/
theorem check_exact_incompatible_iff {a b : Schema} (hex : exactDomain a b = true)
    (hk : WellFormedCover a) :
    (∃ w, check a b = .incompatible w ∧ MinimalWitness a b w) ↔ ¬ Compatible a b := by
  constructor
  · rintro ⟨w, _, ha, hb, _⟩ hc
    exact hb (hc w ha)
  · intro h
    cases he : check a b with
    | compatible => exact (h (check_compatible_sound he)).elim
    | incompatible w => exact ⟨w, rfl, check_incompatible_minimal hex he⟩
    | unknown => exact (check_exact_decisive hex hk he).elim

end Leanpact
