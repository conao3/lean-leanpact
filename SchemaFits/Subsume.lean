import SchemaFits.ScalarSubsume

/-!
# Recursive schema subsumption

`subsumes a b` is a sound decision procedure for `Compatible a b` over the full
recursive `Schema` AST: atomic schemas (scalars, `multipleOf`, arbitrary
`enum`/`const`, arrays with `prefixItems`/`items`/`uniqueItems`/`contains`,
objects with recursive `properties`/`required`/`additionalProperties`/
`minProperties`/`maxProperties`/`propertyNames`/`dependentRequired`/
`dependentSchemas`), boolean combinators (`allOf`, `anyOf`, `oneOf`, `not`),
and conditionals (`if`/`then`/`else`).
-/

namespace SchemaFits

/-! ## Scalar and atomic intersection (for `allOf` and `$ref` + siblings) -/

/-- Intersect two kind sets. -/
def Kinds.inter (a b : Kinds) : Kinds :=
  ⟨a.null && b.null, a.bool && b.bool, a.int && b.int, a.frac && b.frac,
   a.str && b.str, a.arr && b.arr, a.obj && b.obj⟩

theorem Kinds.inter_allows (a b : Kinds) (k : Kind) :
    (a.inter b).allows k = (a.allows k && b.allows k) := by
  cases k <;> rfl

/-- Stronger of two optional lower bounds. -/
def meetLowerOpt : Option Bound → Option Bound → Option Bound
  | none, y => y
  | x, none => x
  | some x, some y =>
    some (if x.val < y.val then y else if y.val < x.val then x else ⟨x.val, x.excl || y.excl⟩)

/-- Stronger of two optional upper bounds. -/
def meetUpperOpt : Option Bound → Option Bound → Option Bound
  | none, y => y
  | x, none => x
  | some x, some y =>
    some (if y.val < x.val then y else if x.val < y.val then x else ⟨x.val, x.excl || y.excl⟩)

/-- Stronger of two optional lower length bounds. -/
def meetMinOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

/-- Stronger of two optional upper length bounds. -/
def meetMaxOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- Intersect two optional primitive enums. -/
def meetEnumOpt : Option (List Prim) → Option (List Prim) → Option (List Prim)
  | none, y => y
  | x, none => x
  | some xs, some ys => some (xs.filter (· ∈ ys))

/-- Sound intersection of two `Scalar` schemas. -/
def mergeScalar (a b : Scalar) : Scalar :=
  { types := a.types.inter b.types
    lower := meetLowerOpt a.lower b.lower
    upper := meetUpperOpt a.upper b.upper
    minLength := meetMinOpt a.minLength b.minLength
    maxLength := meetMaxOpt a.maxLength b.maxLength
    minItems := meetMinOpt a.minItems b.minItems
    maxItems := meetMaxOpt a.maxItems b.maxItems
    enum := meetEnumOpt a.enum b.enum }

theorem meetLowerOpt_sound {x y : Option Bound} {q : Rat}
    (hx : LowerOk x q) (hy : LowerOk y q) : LowerOk (meetLowerOpt x y) q := by
  cases x with
  | none => exact hy
  | some a =>
    cases y with
    | none => exact hx
    | some b =>
      simp only [meetLowerOpt, LowerOk] at hx hy ⊢
      split
      · exact hy
      · split
        · exact hx
        · cases ha : a.excl <;> cases hb : b.excl <;> simp [ha, hb] at hx hy ⊢ <;> grind

theorem meetUpperOpt_sound {x y : Option Bound} {q : Rat}
    (hx : UpperOk x q) (hy : UpperOk y q) : UpperOk (meetUpperOpt x y) q := by
  cases x with
  | none => exact hy
  | some a =>
    cases y with
    | none => exact hx
    | some b =>
      simp only [meetUpperOpt, UpperOk] at hx hy ⊢
      split
      · exact hy
      · split
        · exact hx
        · cases ha : a.excl <;> cases hb : b.excl <;> simp [ha, hb] at hx hy ⊢ <;> grind

theorem meetLen_sound {lo1 hi1 lo2 hi2 : Option Nat} {n : Nat}
    (h1 : LenOk lo1 hi1 n) (h2 : LenOk lo2 hi2 n) :
    LenOk (meetMinOpt lo1 lo2) (meetMaxOpt hi1 hi2) n := by
  constructor
  · intro m hm
    cases lo1 <;> cases lo2 <;> simp [meetMinOpt] at hm
    · subst hm; exact h2.1 _ rfl
    · subst hm; exact h1.1 _ rfl
    · subst hm
      have := h1.1 _ rfl
      have := h2.1 _ rfl
      omega
  · intro m hm
    cases hi1 <;> cases hi2 <;> simp [meetMaxOpt] at hm
    · subst hm; exact h2.2 _ rfl
    · subst hm; exact h1.2 _ rfl
    · subst hm
      have := h1.2 _ rfl
      have := h2.2 _ rfl
      omega

theorem mergeScalar_sound {a b : Scalar} {v : JVal}
    (ha : ScalarAccepts a v) (hb : ScalarAccepts b v) : ScalarAccepts (mergeScalar a b) v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mergeScalar, Kinds.inter_allows, ha.1, hb.1]
  · intro q hq
    exact ⟨meetLowerOpt_sound (ha.2.1 q hq).1 (hb.2.1 q hq).1,
           meetUpperOpt_sound (ha.2.1 q hq).2 (hb.2.1 q hq).2⟩
  · intro t ht
    exact meetLen_sound (ha.2.2.1 t ht) (hb.2.2.1 t ht)
  · intro xs hxs
    exact meetLen_sound (ha.2.2.2.1 xs hxs) (hb.2.2.2.1 xs hxs)
  · intro es hes
    simp only [mergeScalar, meetEnumOpt] at hes
    cases hae : a.enum <;> cases hbe : b.enum <;> simp [hae, hbe] at hes
    · subst hes; exact hb.2.2.2.2 _ hbe
    · subst hes; exact ha.2.2.2.2 _ hae
    · rename_i xs ys
      obtain ⟨p, hp, hpeq⟩ := ha.2.2.2.2 xs hae
      obtain ⟨q, hq, hqeq⟩ := hb.2.2.2.2 ys hbe
      have hpq : p = q := by
        have hv : p.toJVal = q.toJVal := hpeq.trans hqeq.symm
        cases p <;> cases q <;> simp [Prim.toJVal] at hv ⊢ <;> exact hv
      subst hpq
      subst hes
      exact ⟨p, List.mem_filter.2 ⟨hp, decide_eq_true hq⟩, hpeq⟩

theorem accepts_top (v : JVal) : Accepts Schema.top v := by
  rw [Schema.top, Schema.mkAtom, Accepts]
  refine ⟨⟨?_, by intro _ _; exact ⟨trivial, trivial⟩,
    by intro _ _; exact ⟨by simp, by simp⟩,
    by intro _ _; exact ⟨by simp, by simp⟩,
    by simp⟩, by intro _ _; trivial, by simp,
    by intro _ _; exact ⟨by simp, by simp, by simp, by simp⟩,
    by intro _ _; exact ⟨by simp, by simp, by simp, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩⟩
  cases v with
  | num q => simp only [JVal.kind]; split <;> rfl
  | _ => rfl

/-- Combine two optional schemas into their conjunction. -/
def andOptSchema : Option Schema → Option Schema → Option Schema
  | none, y => y
  | x, none => x
  | some x, some y => some (.allOf [x, y])

/-- Combine two prefixItems lists elementwise (accounting for each schema's `items` fallback). -/
def mergePrefix (p1 : List Schema) (i1 : Option Schema) (p2 : List Schema) (i2 : Option Schema) :
    List Schema :=
  let n := max p1.length p2.length
  (List.range n).map fun idx =>
    let s1 := p1[idx]?.orElse fun () => i1
    let s2 := p2[idx]?.orElse fun () => i2
    (andOptSchema s1 s2).getD Schema.top

/-- Combine two property maps (accounting for each schema's `additionalProperties` fallback). -/
def mergeProps (p1 : List (String × Schema)) (a1 : Option Schema)
    (p2 : List (String × Schema)) (a2 : Option Schema) : List (String × Schema) :=
  let keys := (p1.map Prod.fst ++ p2.map Prod.fst).eraseDups
  keys.map fun k =>
    let s1 := (p1.lookup k).orElse fun () => a1
    let s2 := (p2.lookup k).orElse fun () => a2
    (k, (andOptSchema s1 s2).getD Schema.top)

/-- Merge two atomic schemas into a single atomic schema that is implied by their conjunction. -/
def mergeTwoAtoms : Schema → Schema → Option Schema
  | .atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1,
    .atom b2 m2 e2 p2 i2 u2 c2 pr2 r2 a2 min2 max2 pn2 dr2 ds2 =>
    -- Keep the first `multipleOf` / `enumAny` / `contains` when the other is `none` (always sound!).
    let m := match m1, m2 with | some x, _ => some x | none, y => y
    let e := match e1, e2 with | some x, _ => some x | none, y => y
    let c := match c1, c2 with | some x, _ => some x | none, y => y
    some (.atom (mergeScalar b1 b2) m e
      (mergePrefix p1 i1 p2 i2) (andOptSchema i1 i2) (u1 || u2) c
      (mergeProps pr1 a1 pr2 a2) (r1 ++ r2).eraseDups (andOptSchema a1 a2)
      (meetMinOpt min1 min2) (meetMaxOpt max1 max2) (andOptSchema pn1 pn2)
      (dr1 ++ dr2) (ds1 ++ ds2))
  | _, _ => none

/-- Fold a list of schemas by merging consecutive atoms (ignoring non-atoms). -/
def mergeAtomList : List Schema → Option Schema
  | [] => none
  | [s] => match s with | .atom .. => some s | _ => none
  | s :: rest =>
    match mergeAtomList rest with
    | none => match s with | .atom .. => some s | _ => none
    | some acc =>
      match mergeTwoAtoms s acc with
      | some m => some m
      | none => some acc

theorem andOptSchema_sound {o1 o2 : Option Schema} {v : JVal}
    (h1 : ∀ s, o1 = some s → Accepts s v) (h2 : ∀ s, o2 = some s → Accepts s v) :
    ∀ s, andOptSchema o1 o2 = some s → Accepts s v := by
  cases o1 with
  | none => exact h2
  | some s1 =>
    cases o2 with
    | none => exact h1
    | some s2 =>
      intro s hs
      simp only [andOptSchema, Option.some.injEq] at hs
      subst hs
      rw [Accepts]
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact h1 _ rfl
      · exact h2 _ rfl

theorem lookup_map_pair {α : Type} (keys : List String) (f : String → α) (k : String) :
    (keys.map fun key => (key, f key)).lookup k = if keys.contains k then some (f k) else none := by
  induction keys with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup, List.contains_cons]
    cases heq : (k == hd) with
    | true =>
      have hkh : k = hd := beq_iff_eq.1 heq
      subst hkh
      simp
    | false =>
      have hne : (hd == k) = false := by
        cases h : (hd == k)
        · rfl
        · have := beq_iff_eq.1 h; subst this; simp at heq
      simp [ih]

theorem lookup_isSome_iff_mem_map_fst {α : Type} (l : List (String × α)) (k : String) :
    (l.lookup k).isSome ↔ k ∈ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.lookup, List.map_cons, List.mem_cons]
    cases heq : (k == p.1) with
    | true =>
      have := beq_iff_eq.1 heq
      simp [this]
    | false =>
      have hne : k ≠ p.1 := fun h => by subst h; simp at heq
      simp only [ih]
      exact ⟨Or.inr, fun h => h.elim (fun he => False.elim (hne he)) id⟩

theorem mergeTwoAtoms_sound {s1 s2 m : Schema} {v : JVal}
    (hm : mergeTwoAtoms s1 s2 = some m) (h1 : Accepts s1 v) (h2 : Accepts s2 v) :
    Accepts m v := by
  cases s1 with
  | allOf _ | anyOf _ | oneOf _ | not _ | cond _ _ _ | pattern _ | patProps _ _ _ => simp [mergeTwoAtoms] at hm
  | atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1 =>
    cases s2 with
    | allOf _ | anyOf _ | oneOf _ | not _ | cond _ _ _ | pattern _ | patProps _ _ _ => simp [mergeTwoAtoms] at hm
    | atom b2 m2 e2 p2 i2 u2 c2 pr2 r2 a2 min2 max2 pn2 dr2 ds2 =>
      simp only [mergeTwoAtoms, Option.some.injEq] at hm
      subst hm
      rw [Accepts] at h1 h2 ⊢
      obtain ⟨h1s, h1m, h1e, h1arr, h1obj⟩ := h1
      obtain ⟨h2s, h2m, h2e, h2arr, h2obj⟩ := h2
      refine ⟨mergeScalar_sound h1s h2s, ?_, ?_, ?_, ?_⟩
      · intro q hq
        cases m1 with
        | some x => exact h1m q hq
        | none => exact h2m q hq
      · intro es hes
        cases e1 with
        | some x => exact h1e es hes
        | none => exact h2e es hes
      · intro xs hxs
        obtain ⟨h1p, h1i, h1u, h1c⟩ := h1arr xs hxs
        obtain ⟨h2p, h2i, h2u, h2c⟩ := h2arr xs hxs
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro idx s hs x hx
          simp only [mergePrefix, List.getElem?_map] at hs
          by_cases hlt : idx < max p1.length p2.length
          · rw [List.getElem?_range hlt] at hs
            simp only [Option.map_some, Option.some.injEq] at hs
            subst hs
            have hs1 : ∀ t, (p1[idx]?.orElse fun () => i1) = some t → Accepts t x := by
              intro t ht
              cases hp1 : p1[idx]? with
              | some t1 =>
                simp [hp1, Option.orElse] at ht; subst ht; exact h1p idx t1 hp1 x hx
              | none =>
                simp [hp1, Option.orElse] at ht
                have hge : p1.length ≤ idx := by
                  cases Nat.lt_or_ge idx p1.length with
                  | inr hge => exact hge
                  | inl hlt => rw [List.getElem?_eq_getElem hlt] at hp1; cases hp1
                exact h1i t ht idx x hge hx
            have hs2 : ∀ t, (p2[idx]?.orElse fun () => i2) = some t → Accepts t x := by
              intro t ht
              cases hp2 : p2[idx]? with
              | some t2 =>
                simp [hp2, Option.orElse] at ht; subst ht; exact h2p idx t2 hp2 x hx
              | none =>
                simp [hp2, Option.orElse] at ht
                have hge : p2.length ≤ idx := by
                  cases Nat.lt_or_ge idx p2.length with
                  | inr hge => exact hge
                  | inl hlt => rw [List.getElem?_eq_getElem hlt] at hp2; cases hp2
                exact h2i t ht idx x hge hx
            cases ha : andOptSchema (p1[idx]?.orElse fun () => i1) (p2[idx]?.orElse fun () => i2) with
            | none =>
              exact accepts_top x
            | some t =>
              simp only [Option.getD_some]
              exact andOptSchema_sound hs1 hs2 t ha
          · rw [List.getElem?_eq_none (by simp; omega)] at hs; simp at hs
        · intro s hs idx x hge hx
          have hge1 : p1.length ≤ idx := by
            simp only [mergePrefix, List.length_map, List.length_range] at hge; omega
          have hge2 : p2.length ≤ idx := by
            simp only [mergePrefix, List.length_map, List.length_range] at hge; omega
          exact andOptSchema_sound (fun t ht => h1i t ht idx x hge1 hx)
            (fun t ht => h2i t ht idx x hge2 hx) s hs
        · intro hu
          simp only [Bool.or_eq_true] at hu
          rcases hu with h | h
          · exact h1u h
          · exact h2u h
        · intro cs lo hi hc
          cases c1 with
          | some _ => exact h1c cs lo hi hc
          | none => exact h2c cs lo hi hc
      · intro kvs hkvs
        obtain ⟨h1r, h1p, h1a, h1len, h1pn, h1dr, h1ds⟩ := h1obj kvs hkvs
        obtain ⟨h2r, h2p, h2a, h2len, h2pn, h2dr, h2ds⟩ := h2obj kvs hkvs
        refine ⟨?_, ?_, ?_, meetLen_sound h1len h2len, ?_, ?_, ?_⟩
        · intro k hk
          rw [List.mem_eraseDups] at hk
          rcases List.mem_append.1 hk with h | h
          · exact h1r k h
          · exact h2r k h
        · intro k x hkx s hs
          simp only [mergeProps, lookup_map_pair] at hs
          split at hs
          · simp only [Option.some.injEq] at hs
            subst hs
            have hs1 : ∀ t, ((pr1.lookup k).orElse fun () => a1) = some t → Accepts t x := by
              intro t ht
              cases hp1 : pr1.lookup k with
              | some t1 => simp [hp1, Option.orElse] at ht; subst ht; exact h1p k x hkx t1 hp1
              | none => simp [hp1, Option.orElse] at ht; exact h1a k x hkx hp1 t ht
            have hs2 : ∀ t, ((pr2.lookup k).orElse fun () => a2) = some t → Accepts t x := by
              intro t ht
              cases hp2 : pr2.lookup k with
              | some t2 => simp [hp2, Option.orElse] at ht; subst ht; exact h2p k x hkx t2 hp2
              | none => simp [hp2, Option.orElse] at ht; exact h2a k x hkx hp2 t ht
            cases ha : andOptSchema ((pr1.lookup k).orElse fun () => a1) ((pr2.lookup k).orElse fun () => a2) with
            | none =>
              exact accepts_top x
            | some t =>
              simp only [Option.getD_some]
              exact andOptSchema_sound hs1 hs2 t ha
          · simp at hs
        · intro k x hkx hnone s hs
          simp only [mergeProps, lookup_map_pair] at hnone
          split at hnone
          · simp at hnone
          · rename_i hnc
            have hnotmem : k ∉ (pr1.map Prod.fst ++ pr2.map Prod.fst) := by
              intro hm
              apply hnc
              simp [List.mem_eraseDups, hm]
            have hnp1 : pr1.lookup k = none := by
              cases h : pr1.lookup k with
              | none => rfl
              | some _ =>
                have : (pr1.lookup k).isSome := by simp [h]
                rw [lookup_isSome_iff_mem_map_fst] at this
                exact False.elim (hnotmem (List.mem_append_left _ this))
            have hnp2 : pr2.lookup k = none := by
              cases h : pr2.lookup k with
              | none => rfl
              | some _ =>
                have : (pr2.lookup k).isSome := by simp [h]
                rw [lookup_isSome_iff_mem_map_fst] at this
                exact False.elim (hnotmem (List.mem_append_right _ this))
            exact andOptSchema_sound (h1a k x hkx hnp1) (h2a k x hkx hnp2) s hs
        · intro ps hps k x hkx
          exact andOptSchema_sound (fun t ht => h1pn t ht k x hkx)
            (fun t ht => h2pn t ht k x hkx) ps hps
        · intro k rs hmem hpres r hr
          rcases List.mem_append.1 hmem with h | h
          · exact h1dr k rs h hpres r hr
          · exact h2dr k rs h hpres r hr
        · intro k ds hmem hpres
          rcases List.mem_append.1 hmem with h | h
          · exact h1ds k ds h hpres
          · exact h2ds k ds h hpres

theorem mergeAtomList_sound {xs : List Schema} {m : Schema} {v : JVal}
    (hm : mergeAtomList xs = some m) (h : ∀ s ∈ xs, Accepts s v) : Accepts m v := by
  induction xs generalizing m with
  | nil => simp [mergeAtomList] at hm
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [mergeAtomList] at hm
      cases s <;> simp at hm
      subst hm
      exact h _ (List.mem_cons_self ..)
    | cons s2 rest2 =>
      simp only [mergeAtomList] at hm
      cases hrec : mergeAtomList (s2 :: rest2) with
      | none =>
        rw [hrec] at hm
        cases s <;> simp at hm
        subst hm
        exact h _ (List.mem_cons_self ..)
      | some acc =>
        rw [hrec] at hm
        have hacc : Accepts acc v := ih hrec (fun t ht => h t (List.mem_cons_of_mem _ ht))
        dsimp only at hm
        cases htwo : mergeTwoAtoms s acc with
        | some m' =>
          rw [htwo] at hm; cases hm
          exact mergeTwoAtoms_sound htwo (h s (List.mem_cons_self ..)) hacc
        | none =>
          rw [htwo] at hm; cases hm
          exact hacc

/-! ## `multipleOf` subsumption -/

/-- Sound subsumption check for `multipleOf`. -/
def multipleOfSub (aBase : Scalar) (ma mb : Option Rat) : Bool :=
  match mb with
  | none => true
  | some b =>
    if !aBase.types.int && !aBase.types.frac then true
    else if decide (0 < b) then
      match ma with
      | some a => decide ((a / b).den = 1)
      | none => !aBase.types.frac && decide (((1 : Rat) / b).den = 1)
    else false

theorem multipleOfSub_sound {aBase : Scalar} {ma mb : Option Rat} {q : Rat}
    (h : multipleOfSub aBase ma mb = true)
    (ha : ScalarAccepts aBase (.num q)) (hma : MultipleOfOk ma q) :
    MultipleOfOk mb q := by
  cases mb with
  | none => trivial
  | some b =>
    simp only [multipleOfSub] at h
    split at h
    · rename_i hno
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hk := ha.1
      simp only [JVal.kind] at hk
      split at hk <;> simp [Kinds.allows, hno.1, hno.2] at hk
    · split at h
      · rename_i hb
        have hbpos : 0 < b := of_decide_eq_true hb
        have hb0 : b ≠ 0 := by grind
        cases ma with
        | some a =>
          simp only [decide_eq_true_eq] at h
          obtain ⟨_, k, hq⟩ := hma
          refine ⟨hbpos, k * (a / b).num, ?_⟩
          have hab : a / b = ((a / b).num : Rat) := rat_eq_intCast_of_den_eq_one h
          have haeq : a = ((a / b).num : Rat) * b := by
            rw [← hab, Rat.div_mul_cancel hb0]
          rw [Rat.intCast_mul, Rat.mul_assoc, ← haeq, ← hq]
        | none =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
          have hqden : q.den = 1 := by
            have hk := ha.1
            simp only [JVal.kind] at hk
            split at hk
            · assumption
            · simp [Kinds.allows, h.1] at hk
          have hqint : q = (q.num : Rat) := rat_eq_intCast_of_den_eq_one hqden
          have h1b : (1 : Rat) / b = (((1 : Rat) / b).num : Rat) := rat_eq_intCast_of_den_eq_one h.2
          have h1eq : (1 : Rat) = (((1 : Rat) / b).num : Rat) * b := by
            rw [← h1b, Rat.div_mul_cancel hb0]
          refine ⟨hbpos, q.num * ((1 : Rat) / b).num, ?_⟩
          rw [Rat.intCast_mul, Rat.mul_assoc, ← h1eq, Rat.mul_one, ← hqint]
      · simp at h

/-! ## CountSat monotonicity (for `contains` subsumption) -/

theorem countSat_mono {α : Type} {P Q : α → Prop} {xs : List α} {n m : Nat}
    (himp : ∀ x ∈ xs, P x → Q x) (hp : CountSat P xs n) (hq : CountSat Q xs m) : n ≤ m := by
  induction xs generalizing n m with
  | nil => cases hp; cases hq; omega
  | cons x rest ih =>
    have hx := himp x (List.mem_cons_self ..)
    have hr : ∀ y ∈ rest, P y → Q y := fun y hy => himp y (List.mem_cons_of_mem _ hy)
    cases hp with
    | cons_yes hpx hpr =>
      cases hq with
      | cons_yes _ hqr => have := ih hr hpr hqr; omega
      | cons_no hnqx _ => exact False.elim (hnqx (hx hpx))
    | cons_no _ hpr =>
      cases hq with
      | cons_yes _ hqr => have := ih hr hpr hqr; omega
      | cons_no _ hqr => exact ih hr hpr hqr

/-! ## `jsonEq` transitivity (for `enumAny` subsumption) -/

mutual
  theorem jsonEq_trans (a b c : JVal) (h1 : a.jsonEq b) (h2 : b.jsonEq c) : a.jsonEq c := by
    cases a <;> cases b <;> cases c <;> simp [JVal.jsonEq] at h1 h2 ⊢
    · exact h1.trans h2
    · exact h1.trans h2
    · exact h1.trans h2
    · exact jsonEqList_trans _ _ _ h1 h2
    · exact ⟨jsonEqObjSub_trans _ _ _ h1.1 h2.1, jsonEqObjSub_trans _ _ _ h2.2 h1.2⟩
  termination_by sizeOf a + sizeOf b + sizeOf c

  theorem jsonEqList_trans (xs ys zs : List JVal)
      (h1 : JVal.jsonEqList xs ys) (h2 : JVal.jsonEqList ys zs) : JVal.jsonEqList xs zs := by
    cases xs <;> cases ys <;> cases zs <;> simp [JVal.jsonEqList] at h1 h2 ⊢
    exact ⟨jsonEq_trans _ _ _ h1.1 h2.1, jsonEqList_trans _ _ _ h1.2 h2.2⟩
  termination_by sizeOf xs + sizeOf ys + sizeOf zs

  theorem jsonEqObjHas_trans (k : String) (x : JVal) (b c : List (String × JVal))
      (h1 : JVal.jsonEqObjHas k x b) (h2 : JVal.jsonEqObjSub b c) : JVal.jsonEqObjHas k x c := by
    cases b with
    | nil => simp [JVal.jsonEqObjHas] at h1
    | cons p rest =>
      cases p with
      | mk k' y =>
        simp only [JVal.jsonEqObjHas, JVal.jsonEqObjSub] at h1 h2
        rcases h1 with ⟨hk, hxy⟩ | hrest
        · subst hk; exact jsonEqObjHas_lift k x y c hxy h2.1
        · exact jsonEqObjHas_trans k x rest c hrest h2.2
  termination_by sizeOf x + sizeOf b + sizeOf c

  theorem jsonEqObjHas_lift (k : String) (x y : JVal) (c : List (String × JVal))
      (hxy : x.jsonEq y) (h : JVal.jsonEqObjHas k y c) : JVal.jsonEqObjHas k x c := by
    cases c with
    | nil => simp [JVal.jsonEqObjHas] at h
    | cons p rest =>
      cases p with
      | mk k' z =>
        simp only [JVal.jsonEqObjHas] at h ⊢
        rcases h with ⟨hk, hyz⟩ | hrest
        · exact Or.inl ⟨hk, jsonEq_trans x y z hxy hyz⟩
        · exact Or.inr (jsonEqObjHas_lift k x y rest hxy hrest)
  termination_by sizeOf x + sizeOf y + sizeOf c

  theorem jsonEqObjSub_trans (a b c : List (String × JVal))
      (h1 : JVal.jsonEqObjSub a b) (h2 : JVal.jsonEqObjSub b c) : JVal.jsonEqObjSub a c := by
    cases a with
    | nil => simp [JVal.jsonEqObjSub]
    | cons p rest =>
      cases p with
      | mk k x =>
        simp only [JVal.jsonEqObjSub] at h1 ⊢
        exact ⟨jsonEqObjHas_trans k x b c h1.1 h2, jsonEqObjSub_trans rest b c h1.2 h2⟩
  termination_by sizeOf a + sizeOf b + sizeOf c
end

/-! ## Helper accessors for atomic schemas -/

/-- Effective schema for array index `i` in an atomic schema. -/
def atomElemSchema (pref : List Schema) (items : Option Schema) (i : Nat) : Schema :=
  (pref[i]?.orElse fun () => items).getD Schema.top

/-- Effective schema for object property `k` in an atomic schema. -/
def atomPropSchema (props : List (String × Schema)) (add : Option Schema) (k : String) : Schema :=
  ((props.lookup k).orElse fun () => add).getD Schema.top

/-- Computable node count of a `Schema`, used as recursion fuel for `subsumes`. -/
def Schema.nodeCount : Schema → Nat
  | .atom _ _ _ pref items _ cont props _ add _ _ pnames _ depSch =>
    1 + listCount pref + optCount items +
    (match cont with | none => 0 | some (s, _, _) => s.nodeCount) +
    pairCount props + optCount add + optCount pnames + pairCount depSch
  | .allOf xs | .anyOf xs | .oneOf xs => 1 + listCount xs
  | .not s => 1 + s.nodeCount
  | .cond ifS thenS elseS => 1 + ifS.nodeCount + optCount thenS + optCount elseS
  | .pattern _ => 1
  | .patProps pats _ add => 1 + patPairCount pats + optCount add
where
  listCount : List Schema → Nat
    | [] => 0
    | s :: rest => s.nodeCount + listCount rest
  pairCount : List (String × Schema) → Nat
    | [] => 0
    | (_, s) :: rest => s.nodeCount + pairCount rest
  patPairCount : List (Regex × Schema) → Nat
    | [] => 0
    | (_, s) :: rest => s.nodeCount + patPairCount rest
  optCount : Option Schema → Nat
    | none => 0
    | some s => s.nodeCount

/-! ## Mutually recursive `schemaEmpty`, `disjoint`, and `subsumes` (fuel-bounded) -/

mutual
  /-- Sound emptiness check: if `schemaEmptyF fuel s = true`, then `s` accepts no value. -/
  def schemaEmptyF : Nat → Schema → Bool
    | 0, _ => false
    | fuel + 1, .atom base mult enumAny _ _ _ _ props req add minP maxP _ _ _ =>
      scalarEmpty base ||
      (match enumAny with | some [] => true | _ => false) ||
      (match mult with | some m => decide (m ≤ 0) && !base.types.null && !base.types.bool && !base.types.str && !base.types.arr && !base.types.obj | none => false) ||
      (let noNonObj := scalarEmpty base.withoutObj
       let objImp :=
         !base.types.obj ||
         base.enum.isSome ||
         lenEmpty minP maxP ||
         (match maxP with | some m => decide (m < req.eraseDups.length) | none => false) ||
         req.any (fun k => schemaEmptyF fuel (atomPropSchema props add k))
       noNonObj && objImp)
    | fuel + 1, .allOf xs =>
      xs.any (schemaEmptyF fuel) ||
      (match mergeAtomList xs with | some m => schemaEmptyF fuel m | none => false)
    | fuel + 1, .anyOf xs => xs.all (schemaEmptyF fuel)
    | fuel + 1, .oneOf xs => xs.all (schemaEmptyF fuel)
    | fuel + 1, .not s => subsumesF fuel Schema.top s
    | fuel + 1, .cond ifS thenS elseS =>
      (match thenS with | some t => schemaEmptyF fuel t | none => schemaEmptyF fuel ifS) &&
      (match elseS with | some e => schemaEmptyF fuel e | none => subsumesF fuel Schema.top ifS)
    | _ + 1, .pattern _ => false
    | _ + 1, .patProps _ _ _ => false

  /-- Sound disjointness check: if `disjointF fuel a b = true`, then no value is accepted by both. -/
  def disjointF : Nat → Schema → Schema → Bool
    | 0, _, _ => false
    | fuel + 1, a, b =>
      schemaEmptyF fuel a || schemaEmptyF fuel b ||
      match a, b with
      | .not a', b' => subsumesF fuel b' a'
      | a', .not b' => subsumesF fuel a' b'
      | .allOf xs, b' => xs.any (fun x => disjointF fuel x b')
      | a', .allOf ys => ys.any (fun y => disjointF fuel a' y)
      | .anyOf xs, b' => xs.all (fun x => disjointF fuel x b')
      | a', .anyOf ys => ys.all (fun y => disjointF fuel a' y)
      | .oneOf xs, b' => xs.all (fun x => disjointF fuel x b')
      | a', .oneOf ys => ys.all (fun y => disjointF fuel a' y)
      | .atom b1 _ _ _ _ _ _ pr1 r1 a1 _ _ _ _ _, .atom b2 _ _ _ _ _ _ pr2 r2 a2 _ _ _ _ _ =>
        scalarEmpty (mergeScalar b1 b2) ||
        ((let nonObjEmpty := scalarEmpty (mergeScalar b1 b2).withoutObj
          let commonReq := (r1 ++ r2).eraseDups
          nonObjEmpty && commonReq.any (fun k =>
            disjointF fuel (atomPropSchema pr1 a1 k) (atomPropSchema pr2 a2 k))))
      | _, _ => false

  /-- Sound subsumption check: if `subsumesF fuel a b = true`, then `Compatible a b`. -/
  def subsumesF : Nat → Schema → Schema → Bool
    | 0, _, _ => false
    | fuel + 1, a, b =>
      if schemaEmptyF fuel a then true
      else match a, b with
      | _, .allOf ys => ys.all (fun y => subsumesF fuel a y)
      | .anyOf xs, _ => xs.all (fun x => subsumesF fuel x b)
      | .oneOf xs, _ => xs.all (fun x => subsumesF fuel x b)
      | .allOf xs, _ =>
        xs.any (fun x => subsumesF fuel x b) ||
        (match mergeAtomList xs with | some m => subsumesF fuel m b | none => false)
      | _, .anyOf ys => ys.any (fun y => subsumesF fuel a y)
      | _, .oneOf ys =>
        match ys with
        | [y] => subsumesF fuel a y
        | _ =>
          ys.zipIdx.any fun (yi, i) =>
            subsumesF fuel a yi &&
            ys.zipIdx.all fun (yj, j) => i == j || disjointF fuel a yj
      | .not a', .not b' => subsumesF fuel b' a'
      | _, .not b' => disjointF fuel a b'
      | .not (.not a'), _ => subsumesF fuel a' b
      | .cond ifA thenA elseA, .cond ifB thenB elseB =>
        (subsumesF fuel ifA ifB && subsumesF fuel ifB ifA &&
          (match thenB with
           | none => true
           | some tb =>
             match thenA with
             | some ta => subsumesF fuel ta tb || subsumesF fuel (.allOf [ifA, ta]) tb
             | none => subsumesF fuel ifA tb) &&
          (match elseB with
           | none => true
           | some eb =>
             match elseA with
             | some ea => subsumesF fuel ea eb
             | none => subsumesF fuel (.not ifA) eb)) ||
        ((match thenA with | some t => subsumesF fuel t b | none => subsumesF fuel ifA b) &&
         (match elseA with | some e => subsumesF fuel e b | none => subsumesF fuel (.not ifA) b))
      | .cond ifA thenA elseA, _ =>
        (match thenA with | some t => subsumesF fuel t b | none => subsumesF fuel ifA b) &&
        (match elseA with | some e => subsumesF fuel e b | none => subsumesF fuel (.not ifA) b)
      | _, .cond ifB thenB elseB =>
        (match thenB with | none => true | some t => disjointF fuel a ifB || subsumesF fuel a t) &&
        (match elseB with | none => true | some e => subsumesF fuel a ifB || subsumesF fuel a e)
      | .pattern rx1, .pattern rx2 => Regex.subsumes rx1 rx2
      | .atom b1 _ _ _ _ _ _ _ _ _ _ _ _ _ _, .pattern rx2 =>
        !b1.types.str ||
        (match b1.enum with
         | some es => es.all (fun | .str t => rx2.matchesB t | _ => true)
         | none => false)
      | .patProps pats1 kk1 add1, .patProps pats2 kk2 add2 =>
        let patsOk := pats2.all fun (rx2, s2) =>
          pats1.any (fun (rx1, s1) => Regex.subsumes rx2 rx1 && subsumesF fuel s1 s2) ||
          (kk1.isEmpty && pats1.isEmpty &&
            match add1 with | some a1 => subsumesF fuel a1 s2 | none => subsumesF fuel Schema.top s2)
        let addOk :=
          match add2 with
          | none => true
          | some a2 =>
            kk1.all (fun k => kk2.contains k || pats2.any (fun (rx2, _) => rx2.matchesB k)) &&
            pats1.all (fun (rx1, s1) =>
              subsumesF fuel s1 a2 || pats2.any (fun (rx2, _) => Regex.subsumes rx1 rx2)) &&
            (match add1 with | none => subsumesF fuel Schema.top a2 | some a1 => subsumesF fuel a1 a2)
        patsOk && addOk
      | .atom b1 _ _ _ _ _ _ pr1 _ a1 _ _ _ _ _, .patProps pats2 kk2 add2 =>
        !b1.types.obj || (pats2.isEmpty && add2.isNone) ||
        (let a1s := a1.getD Schema.top
         let patsOk := pats2.all fun (rx2, s2) =>
           subsumesF fuel a1s s2 &&
           pr1.all (fun (k, sp) => !rx2.matchesB k || subsumesF fuel sp s2)
         let addOk :=
           match add2 with
           | none => true
           | some a2 =>
             subsumesF fuel a1s a2 &&
             pr1.all (fun (k, sp) =>
               kk2.contains k || pats2.any (fun (rx2, _) => rx2.matchesB k) || subsumesF fuel sp a2)
         patsOk && addOk)
      | .atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1,
        .atom b2 m2 e2 p2 i2 u2 c2 pr2 r2 a2 min2 max2 pn2 dr2 ds2 =>
        let objImp1 :=
          !b1.types.obj || b1.enum.isSome || lenEmpty min1 max1 ||
          (max1.elim false fun m => decide (m < r1.eraseDups.length)) ||
          r1.any (fun k => schemaEmptyF fuel (atomPropSchema pr1 a1 k))
        let scalarOk :=
          if objImp1 then scalarSub b1.withoutObj b2
          else scalarSub b1 b2
        let multOk := multipleOfSub b1 m1 m2
        let enumAnyOk :=
          match e2 with
          | none => true
          | some es2 =>
            match e1 with
            | none => false
            | some es1 => es1.all (fun x => es2.any (fun y => x.jsonEqB y))
        let arrEmpty1 := !b1.types.arr || b1.enum.isSome || lenEmpty b1.minItems b1.maxItems
        let arrOk :=
          if arrEmpty1 then true
          else
            let maxPref := max p1.length p2.length
            let prefOk := (List.range maxPref).all fun idx =>
              subsumesF fuel (atomElemSchema p1 i1 idx) (atomElemSchema p2 i2 idx)
            let itemsOk :=
              match i2 with
              | none => true
              | some s2 => subsumesF fuel (i1.getD Schema.top) s2
            let uniqOk :=
              !u2 || u1 || (match b1.maxItems with | some m => decide (m ≤ 1) | none => false)
            let contOk :=
              match c2 with
              | none => true
              | some (bc, blo, bhi) =>
                match c1 with
                | none => decide (blo = 0) && bhi.isNone
                | some (ac, alo, ahi) =>
                  if bhi.isNone then decide (blo ≤ alo) && subsumesF fuel ac bc
                  else subsumesF fuel ac bc && subsumesF fuel bc ac &&
                    decide (blo ≤ alo) && lenHiSub ahi bhi
            prefOk && itemsOk && uniqOk && contOk
        let objOk :=
          if objImp1 then true
          else
            let reqOk := r2.all (fun k => r1.contains k)
            let keys := (pr1.map Prod.fst ++ pr2.map Prod.fst).eraseDups
            let propsOk := keys.all fun k =>
              subsumesF fuel (atomPropSchema pr1 a1 k) (atomPropSchema pr2 a2 k)
            let addOk :=
              match a2 with
              | none => true
              | some s2 => subsumesF fuel (a1.getD Schema.top) s2
            let minEff := max (min1.getD 0) r1.eraseDups.length
            let minPOk := match min2 with | none => true | some m => decide (m ≤ minEff)
            let maxPOk := lenHiSub max1 max2
            let pnamesOk :=
              match pn2 with
              | none => true
              | some bp =>
                match pn1 with
                | some ap => subsumesF fuel ap bp
                | none =>
                  subsumesF fuel (Schema.mkAtom { types := { Kinds.none with str := true } }) bp
            let depReqOk := dr2.all fun (k, brs) =>
              brs.all (fun r => r1.contains r) ||
              dr1.any (fun (k', ars) => k' == k && brs.all (fun r => ars.contains r))
            let depSchOk := ds2.all fun (k, bds) =>
              subsumesF fuel a bds ||
              ds1.any (fun (k', ads) => k' == k && subsumesF fuel ads bds)
            reqOk && propsOk && addOk && minPOk && maxPOk && pnamesOk && depReqOk && depSchOk
        scalarOk && multOk && enumAnyOk && arrOk && objOk
      | _, _ => false
end

/-- Direct finite-domain subsumption for primitive `enum`/`const` schemas
against any target schema `b`. -/
def primEnumSubsumes (a b : Schema) : Bool :=
  match a with
  | .atom b1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    match b1.enum with
    | some ps => ps.all (fun p => !validate a p.toJVal || validate b p.toJVal)
    | none => false
  | _ => false

/-- Top-level recursive subsumption check. -/
def subsumes (a b : Schema) : Bool :=
  primEnumSubsumes a b || subsumesF (a.nodeCount + b.nodeCount + 32) a b

/-! ## Soundness proofs -/

theorem scalarAccepts_withoutObj {s : Scalar} {v : JVal}
    (h : ScalarAccepts s v) (hne : ∀ kvs, v ≠ .obj kvs) : ScalarAccepts s.withoutObj v := by
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hk := h.1
  cases v with
  | obj kvs => exact False.elim (hne kvs rfl)
  | num q =>
    by_cases hq : q.den = 1 <;> simpa [Scalar.withoutObj, JVal.kind, Kinds.allows, hq] using hk
  | _ => simpa [Scalar.withoutObj, JVal.kind, Kinds.allows] using hk

theorem nodup_reverse_list {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.1 h
    rw [List.reverse_cons]
    have hrev := nodup_reverse_list hxs
    rw [List.nodup_append]
    refine ⟨hrev, (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩), fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    intro heq; subst heq
    exact hx (List.mem_reverse.1 ha)

theorem nodup_eraseDups_list {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  have h : ∀ (xs seen : List α), seen.Nodup → (List.eraseDupsBy.loop (· == ·) xs seen).Nodup := by
    intro xs
    induction xs with
    | nil => intro seen hs; simpa [List.eraseDupsBy.loop] using nodup_reverse_list hs
    | cons x rest ih =>
      intro seen hs
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih seen hs
      · rename_i hnot
        have hxnot : x ∉ seen := by
          intro hm
          have ht : seen.any (fun x2 => x == x2) = true :=
            List.any_eq_true.2 ⟨x, hm, beq_self_eq_true x⟩
          rw [hnot] at ht; cases ht
        exact ih (x :: seen) (List.nodup_cons.2 ⟨hxnot, hs⟩)
  exact h l [] List.nodup_nil

theorem required_le_eraseDups_keys {req : List String} {kvs : List (String × JVal)}
    (h : ∀ k ∈ req, ∃ x, (k, x) ∈ kvs) :
    req.eraseDups.length ≤ (kvs.map Prod.fst).eraseDups.length := by
  apply nodup_length_le_of_subset _ _ (nodup_eraseDups_list req)
  intro k hk
  rw [List.mem_eraseDups] at hk ⊢
  obtain ⟨x, hx⟩ := h k hk
  exact List.mem_map.2 ⟨(k, x), hx, rfl⟩

theorem allUniqueJson_of_length_le_one : ∀ {xs : List JVal}, xs.length ≤ 1 → AllUniqueJson xs
  | [], _ => trivial
  | [_], _ => ⟨by simp, trivial⟩
  | _ :: _ :: _, h => by simp at h

theorem countSat_congr_iff {α : Type} {P Q : α → Prop} {xs : List α} {n : Nat}
    (h : ∀ x ∈ xs, P x ↔ Q x) (hc : CountSat P xs n) : CountSat Q xs n :=
  (countSat_iff_congr h).1 hc

theorem countSat_unique {α : Type} {P : α → Prop} {xs : List α} {n m : Nat}
    (h1 : CountSat P xs n) (h2 : CountSat P xs m) : n = m := by
  induction xs generalizing n m with
  | nil => cases h1; cases h2; rfl
  | cons x rest ih =>
    cases h1 with
    | cons_yes hp hr1 =>
      cases h2 with
      | cons_yes _ hr2 => exact congrArg Nat.succ (ih hr1 hr2)
      | cons_no hnp _ => exact False.elim (hnp hp)
    | cons_no hnp hr1 =>
      cases h2 with
      | cons_yes hp _ => exact False.elim (hnp hp)
      | cons_no _ hr2 => exact ih hr1 hr2

theorem countSat_exists_of_dec {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    ∃ n, CountSat P xs n := by
  induction xs with
  | nil => exact ⟨0, CountSat.nil⟩
  | cons x rest ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases hp : P x
    · exact ⟨n + 1, CountSat.cons_yes hp hn⟩
    · exact ⟨n, CountSat.cons_no hp hn⟩

theorem countSat_exists_accepts (s : Schema) (xs : List JVal) :
    ∃ n, CountSat (Accepts s) xs n := by
  refine ⟨xs.countP (validate s), ?_⟩
  have h := (countP_eq_iff_countSat (validate s) xs (xs.countP (validate s))).1 rfl
  exact (countSat_iff_congr fun x _ => validate_iff s x).1 h

theorem countSat_one_of_unique {xs : List Schema} {v : JVal} {i : Nat} {yi : Schema}
    (hi : xs[i]? = some yi) (hacc : Accepts yi v)
    (hother : ∀ (j : Nat) (yj : Schema), xs[j]? = some yj → j ≠ i → ¬ Accepts yj v) :
    CountSat (fun s : { x // x ∈ xs } => Accepts s.1 v) xs.attach 1 := by
  have hcnt : xs.attach.countP (fun s : { x // x ∈ xs } => validate s.1 v) = 1 := by
    suffices ∀ (ys : List Schema) (idx : Nat) (y0 : Schema),
        ys[idx]? = some y0 → validate y0 v = true →
        (∀ j yj, ys[j]? = some yj → j ≠ idx → validate yj v = false) →
        ys.attach.countP (fun s : { x // x ∈ ys } => validate s.1 v) = 1 by
      apply this xs i yi hi ((validate_iff yi v).2 hacc)
      intro j yj hj hne
      cases hv : validate yj v
      · rfl
      · exact False.elim (hother j yj hj hne ((validate_iff yj v).1 hv))
    intro ys
    induction ys with
    | nil => intro _ _ h; simp at h
    | cons hd tl ih =>
      intro idx y0 hget hval hoth
      rw [List.attach_cons, List.countP_cons]
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [hval, ite_true]
        have htl : (tl.attach.map fun s => (⟨s.1, List.mem_cons_of_mem _ s.2⟩ : { x // x ∈ hd :: tl })).countP
            (fun s => validate s.1 v) = 0 := by
          rw [List.countP_map, List.countP_eq_zero]
          intro ⟨s, hs⟩ _
          rw [List.mem_iff_getElem?] at hs
          obtain ⟨j, hj⟩ := hs
          have := hoth (j + 1) s (by simpa using hj) (by omega)
          simp [Function.comp, this]
        omega
      | succ idx' =>
        simp only [List.getElem?_cons_succ] at hget
        have hhd : validate hd v = false := hoth 0 hd rfl (by omega)
        simp only [hhd, Bool.false_eq_true, ite_false, List.countP_map]
        exact ih idx' y0 hget hval (fun j yj hj hne => hoth (j + 1) yj (by simpa using hj) (by omega))
  have hc := (countP_eq_iff_countSat (fun s : { x // x ∈ xs } => validate s.1 v) xs.attach 1).1 hcnt
  exact (countSat_iff_congr fun s _ => validate_iff s.1 v).1 hc

theorem mem_of_countSat_pos {α : Type} {P : α → Prop} {xs : List α} {n : Nat}
    (hc : CountSat P xs (n + 1)) : ∃ x ∈ xs, P x := by
  induction xs generalizing n with
  | nil => cases hc
  | cons x rest ih =>
    cases hc with
    | cons_yes hp _ => exact ⟨x, List.mem_cons_self .., hp⟩
    | cons_no _ hr =>
      obtain ⟨y, hy, hpy⟩ := ih hr
      exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-- Combined soundness theorem for `schemaEmptyF`, `disjointF`, and `subsumesF`. -/
theorem subsumesF_sound_all : ∀ (fuel : Nat),
    (∀ a, schemaEmptyF fuel a = true → ∀ v, ¬ Accepts a v) ∧
    (∀ a b, disjointF fuel a b = true → ∀ v, Accepts a v → ¬ Accepts b v) ∧
    (∀ a b, subsumesF fuel a b = true → Compatible a b)
  | 0 => ⟨fun _ h => by simp [schemaEmptyF] at h,
          fun _ _ h => by simp [disjointF] at h,
          fun _ _ h => by simp [subsumesF] at h⟩
  | fuel + 1 =>
    let ⟨ihEmpty, ihDisj, ihSub⟩ := subsumesF_sound_all fuel
    have hEmpty : ∀ a, schemaEmptyF (fuel + 1) a = true → ∀ v, ¬ Accepts a v := by
      intro a h v hv
      cases a with
      | atom base mult enumAny pref items uniq cont props req add minP maxP pnames depReq depSch =>
        simp only [schemaEmptyF, Bool.or_eq_true, Bool.and_eq_true] at h
        rw [Accepts] at hv
        obtain ⟨hvs, hvm, hve, _, hvobj⟩ := hv
        rcases h with (((h1 | h2) | h3) | ⟨h4a, h4b⟩)
        · exact (scalarEmpty_iff base).1 h1 ⟨v, hvs⟩
        · cases enumAny with
          | none => simp at h2
          | some es =>
            cases es with
            | nil => obtain ⟨_, hmem, _⟩ := hve [] rfl; cases hmem
            | cons _ _ => simp at h2
        · cases mult with
          | none => simp at h3
          | some m =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
            cases v with
            | num q => obtain ⟨hmpos, _⟩ := hvm q rfl; grind
            | null => have := hvs.1; simp [JVal.kind, Kinds.allows, h3.1.1.1.1.2] at this
            | bool _ => have := hvs.1; simp [JVal.kind, Kinds.allows, h3.1.1.1.2] at this
            | str _ => have := hvs.1; simp [JVal.kind, Kinds.allows, h3.1.1.2] at this
            | arr _ => have := hvs.1; simp [JVal.kind, Kinds.allows, h3.1.2] at this
            | obj _ => have := hvs.1; simp [JVal.kind, Kinds.allows, h3.2] at this
        · cases v with
          | obj kvs =>
            obtain ⟨hreq, hprops, hadd, hlen, _, _, _⟩ := hvobj kvs rfl
            rcases h4b with ((((hno | henum) | hlemp) | hmaxr) | hreqe)
            · have := hvs.1; simp [JVal.kind, Kinds.allows] at this; simp [this] at hno
            · cases he : base.enum with
              | none => simp [he] at henum
              | some es =>
                obtain ⟨p, _, hp⟩ := hvs.2.2.2.2 es he
                cases p <;> simp [Prim.toJVal] at hp
            · exact (lenEmpty_iff minP maxP).1 hlemp ⟨_, hlen⟩
            · cases hmp : maxP with
              | none => simp [hmp] at hmaxr
              | some m =>
                simp only [hmp, decide_eq_true_eq] at hmaxr
                have h1 := hlen.2 m hmp
                have h2 := required_le_eraseDups_keys hreq
                omega
            · rw [List.any_eq_true] at hreqe
              obtain ⟨k, hk, hemp⟩ := hreqe
              obtain ⟨x, hx⟩ := hreq k hk
              have hacc : Accepts (atomPropSchema props add k) x := by
                unfold atomPropSchema
                cases hp : props.lookup k with
                | some s => simp [Option.orElse]; exact hprops k x hx s hp
                | none =>
                  cases ha : add with
                  | some s => simp [Option.orElse]; exact hadd k x hx hp s ha
                  | none => simp [Option.orElse]; exact accepts_top x
              exact ihEmpty _ hemp x hacc
          | null | bool _ | num _ | str _ | arr _ =>
            exact (scalarEmpty_iff base.withoutObj).1 h4a ⟨_, scalarAccepts_withoutObj hvs (by intro _ h; cases h)⟩
      | allOf xs =>
        simp only [schemaEmptyF, Bool.or_eq_true, List.any_eq_true] at h
        rw [Accepts] at hv
        rcases h with ⟨s, hs, hemp⟩ | hm
        · exact ihEmpty s hemp v (hv s hs)
        · cases hml : mergeAtomList xs with
          | none => simp [hml] at hm
          | some m =>
            rw [hml] at hm
            exact ihEmpty m hm v (mergeAtomList_sound hml hv)
      | anyOf xs =>
        simp only [schemaEmptyF, List.all_eq_true] at h
        rw [Accepts] at hv
        obtain ⟨⟨s, hs⟩, hvs⟩ := hv
        exact ihEmpty s (h s hs) v hvs
      | oneOf xs =>
        simp only [schemaEmptyF, List.all_eq_true] at h
        rw [Accepts] at hv
        obtain ⟨⟨s, hs⟩, _, hvs⟩ := mem_of_countSat_pos hv
        exact ihEmpty s (h s hs) v hvs
      | not s =>
        simp only [schemaEmptyF] at h
        rw [Accepts] at hv
        exact hv (ihSub Schema.top s h v (accepts_top v))
      | cond ifS thenS elseS =>
        simp only [schemaEmptyF, Bool.and_eq_true] at h
        rw [Accepts] at hv
        by_cases hif : Accepts ifS v
        · cases ht : thenS with
          | none => rw [ht] at h; exact ihEmpty ifS h.1 v hif
          | some t => rw [ht] at h; exact ihEmpty t h.1 v (hv.1 hif t ht)
        · cases he : elseS with
          | none => rw [he] at h; exact hif (ihSub Schema.top ifS h.2 v (accepts_top v))
          | some e => rw [he] at h; exact ihEmpty e h.2 v (hv.2 hif e he)
      | pattern _ => simp [schemaEmptyF] at h
      | patProps _ _ _ => simp [schemaEmptyF] at h
    have hDisj : ∀ a b, disjointF (fuel + 1) a b = true → ∀ v, Accepts a v → ¬ Accepts b v := by
      intro a b h v ha hb
      simp only [disjointF, Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · exact ihEmpty a h1 v ha
      · exact ihEmpty b h2 v hb
      · cases a with
        | not a' => rw [Accepts] at ha; exact ha (ihSub b a' h3 v hb)
        | allOf xs =>
          cases b with
          | not b' => rw [Accepts] at hb; exact hb (ihSub (.allOf xs) b' h3 v ha)
          | _ =>
            rw [List.any_eq_true] at h3
            obtain ⟨x, hx, hd⟩ := h3
            rw [Accepts] at ha
            exact ihDisj x _ hd v (ha x hx) hb
        | anyOf xs =>
          cases b with
          | not b' => rw [Accepts] at hb; exact hb (ihSub (.anyOf xs) b' h3 v ha)
          | allOf ys =>
            rw [List.any_eq_true] at h3
            obtain ⟨y, hy, hd⟩ := h3
            rw [Accepts] at hb
            exact ihDisj _ y hd v ha (hb y hy)
          | _ =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihDisj x _ (h3 x hx) v hxa hb
        | oneOf xs =>
          cases b with
          | not b' => rw [Accepts] at hb; exact hb (ihSub (.oneOf xs) b' h3 v ha)
          | allOf ys =>
            rw [List.any_eq_true] at h3
            obtain ⟨y, hy, hd⟩ := h3
            rw [Accepts] at hb
            exact ihDisj _ y hd v ha (hb y hy)
          | anyOf ys =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at hb
            obtain ⟨⟨y, hy⟩, hyb⟩ := hb
            exact ihDisj _ y (h3 y hy) v ha hyb
          | _ =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihDisj x _ (h3 x hx) v hxa hb
        | cond ifA thenA elseA | pattern _ | patProps _ _ _ =>
          cases b with
          | not b' => rw [Accepts] at hb; exact hb (ihSub _ b' h3 v ha)
          | allOf ys =>
            rw [List.any_eq_true] at h3
            obtain ⟨y, hy, hd⟩ := h3
            rw [Accepts] at hb
            exact ihDisj _ y hd v ha (hb y hy)
          | anyOf ys =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at hb
            obtain ⟨⟨y, hy⟩, hyb⟩ := hb
            exact ihDisj _ y (h3 y hy) v ha hyb
          | oneOf ys =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at hb
            obtain ⟨⟨y, hy⟩, _, hyb⟩ := mem_of_countSat_pos hb
            exact ihDisj _ y (h3 y hy) v ha hyb
          | _ => simp at h3
        | atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1 =>
          cases b with
          | not b' => rw [Accepts] at hb; exact hb (ihSub _ b' h3 v ha)
          | allOf ys =>
            rw [List.any_eq_true] at h3
            obtain ⟨y, hy, hd⟩ := h3
            rw [Accepts] at hb
            exact ihDisj _ y hd v ha (hb y hy)
          | anyOf ys =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at hb
            obtain ⟨⟨y, hy⟩, hyb⟩ := hb
            exact ihDisj _ y (h3 y hy) v ha hyb
          | oneOf ys =>
            rw [List.all_eq_true] at h3
            rw [Accepts] at hb
            obtain ⟨⟨y, hy⟩, _, hyb⟩ := mem_of_countSat_pos hb
            exact ihDisj _ y (h3 y hy) v ha hyb
          | cond _ _ _ | pattern _ | patProps _ _ _ => simp at h3
          | atom b2 m2 e2 p2 i2 u2 c2 pr2 r2 a2 min2 max2 pn2 dr2 ds2 =>
            rw [Accepts] at ha hb
            simp only [Bool.or_eq_true, Bool.and_eq_true] at h3
            have hm : ScalarAccepts (mergeScalar b1 b2) v := mergeScalar_sound ha.1 hb.1
            rcases h3 with hsc | ⟨hno, hcr⟩
            · exact (scalarEmpty_iff _).1 hsc ⟨v, hm⟩
            · cases v with
              | obj kvs =>
                rw [List.any_eq_true] at hcr
                obtain ⟨k, hk, hdk⟩ := hcr
                rw [List.mem_eraseDups, List.mem_append] at hk
                have hex : ∃ x, (k, x) ∈ kvs := by
                  rcases hk with h1 | h2
                  · exact (ha.2.2.2.2 kvs rfl).1 k h1
                  · exact (hb.2.2.2.2 kvs rfl).1 k h2
                obtain ⟨x, hx⟩ := hex
                have hax : Accepts (atomPropSchema pr1 a1 k) x := by
                  unfold atomPropSchema
                  cases hp : pr1.lookup k with
                  | some s => simp [Option.orElse]; exact (ha.2.2.2.2 kvs rfl).2.1 k x hx s hp
                  | none =>
                    cases had : a1 with
                    | some s => simp [Option.orElse]; exact (ha.2.2.2.2 kvs rfl).2.2.1 k x hx hp s had
                    | none => simp [Option.orElse]; exact accepts_top x
                have hbx : Accepts (atomPropSchema pr2 a2 k) x := by
                  unfold atomPropSchema
                  cases hp : pr2.lookup k with
                  | some s => simp [Option.orElse]; exact (hb.2.2.2.2 kvs rfl).2.1 k x hx s hp
                  | none =>
                    cases had : a2 with
                    | some s => simp [Option.orElse]; exact (hb.2.2.2.2 kvs rfl).2.2.1 k x hx hp s had
                    | none => simp [Option.orElse]; exact accepts_top x
                exact ihDisj _ _ hdk x hax hbx
              | null | bool _ | num _ | str _ | arr _ =>
                exact (scalarEmpty_iff _).1 hno ⟨_, scalarAccepts_withoutObj hm (by intro _ h; cases h)⟩
    have hSub : ∀ a b, subsumesF (fuel + 1) a b = true → Compatible a b := by
      intro a b h v ha
      unfold subsumesF at h
      split at h
      · rename_i hemp; exact False.elim (ihEmpty a hemp v ha)
      · cases b with
        | allOf ys =>
          rw [Accepts]
          rw [List.all_eq_true] at h
          intro y hy
          exact ihSub a y (h y hy) v ha
        | anyOf ys =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | _ =>
            rw [List.any_eq_true] at h
            obtain ⟨y, hy, hsub⟩ := h
            rw [Accepts]
            exact ⟨⟨y, hy⟩, ihSub _ y hsub v ha⟩
        | oneOf ys =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | _ =>
            rw [Accepts]
            cases ys with
            | nil => simp at h
            | cons y0 yrest =>
              cases yrest with
              | nil =>
                have hy0 : Accepts y0 v := ihSub _ y0 h v ha
                exact countSat_one_of_unique (i := 0) (yi := y0) rfl hy0 (by
                  intro j yj hj hne
                  cases j with
                  | zero => omega
                  | succ j' => simp at hj)
              | cons y1 yrest2 =>
                rw [List.any_eq_true] at h
                obtain ⟨⟨yi, i⟩, hmemi, hcond⟩ := h
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                obtain ⟨hsubi, hdisj⟩ := hcond
                rw [List.mem_zipIdx_iff_getElem?] at hmemi
                simp only at hmemi
                refine countSat_one_of_unique (i := i) (yi := yi) hmemi (ihSub _ yi hsubi v ha) ?_
                intro j yj hj hne
                have hmemj : (yj, j) ∈ (y0 :: y1 :: yrest2).zipIdx := by
                  rw [List.mem_zipIdx_iff_getElem?]; simpa using hj
                rcases hdisj (yj, j) hmemj with heq | hd
                · exact False.elim (hne heq.symm)
                · exact ihDisj _ yj hd v ha
        | not b' =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | not a' =>
            rw [Accepts] at ha ⊢
            intro hb'
            exact ha (ihSub b' a' h v hb')
          | _ =>
            rw [Accepts]
            exact ihDisj _ b' h v ha
        | cond ifB thenB elseB =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | not a' =>
            cases a' with
            | not a'' =>
              exact ihSub a'' _ h v (Classical.byContradiction fun hna => by
                rw [Accepts] at ha; exact ha (by rw [Accepts]; exact hna))
            | _ =>
              simp only [Bool.and_eq_true] at h
              rw [Accepts]
              constructor
              · intro hif t ht
                rw [ht] at h; simp only [Bool.or_eq_true] at h
                rcases h.1 with hd | hst
                · exact False.elim (ihDisj _ ifB hd v ha hif)
                · exact ihSub _ t hst v ha
              · intro hnif e he
                rw [he] at h; simp only [Bool.or_eq_true] at h
                rcases h.2 with hsif | hse
                · exact False.elim (hnif (ihSub _ ifB hsif v ha))
                · exact ihSub _ e hse v ha
          | cond ifA thenA elseA =>
            simp only [Bool.or_eq_true, Bool.and_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨⟨⟨hifAB, hifBA⟩, hThen⟩, hElse⟩ | ⟨hThen, hElse⟩
            · rw [Accepts]
              constructor
              · intro hifB tb htb
                have hifA : Accepts ifA v := ihSub ifB ifA hifBA v hifB
                rw [htb] at hThen
                cases hta : thenA with
                | none => rw [hta] at hThen; exact ihSub ifA tb hThen v hifA
                | some ta =>
                  rw [hta] at hThen; simp only [Bool.or_eq_true] at hThen
                  rcases hThen with hs | hall
                  · exact ihSub ta tb hs v (ha.1 hifA ta hta)
                  · exact ihSub (.allOf [ifA, ta]) tb hall v (by
                      rw [Accepts]; intro s hs
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                      rcases hs with rfl | rfl
                      · exact hifA
                      · exact ha.1 hifA s hta)
              · intro hnifB eb heb
                have hnifA : ¬ Accepts ifA v := fun hifA => hnifB (ihSub ifA ifB hifAB v hifA)
                rw [heb] at hElse
                cases hea : elseA with
                | none => rw [hea] at hElse; exact ihSub (.not ifA) eb hElse v (by rw [Accepts]; exact hnifA)
                | some ea => rw [hea] at hElse; exact ihSub ea eb hElse v (ha.2 hnifA ea hea)
            · by_cases hif : Accepts ifA v
              · cases ht : thenA with
                | none => rw [ht] at hThen; exact ihSub ifA _ hThen v hif
                | some t => rw [ht] at hThen; exact ihSub t _ hThen v (ha.1 hif t ht)
              · cases he : elseA with
                | none => rw [he] at hElse; exact ihSub (.not ifA) _ hElse v (by rw [Accepts]; exact hif)
                | some e => rw [he] at hElse; exact ihSub e _ hElse v (ha.2 hif e he)
          | _ =>
            simp only [Bool.and_eq_true] at h
            rw [Accepts]
            constructor
            · intro hif t ht
              rw [ht] at h
              simp only [Bool.or_eq_true] at h
              rcases h.1 with hd | hst
              · exact False.elim (ihDisj _ ifB hd v ha hif)
              · exact ihSub _ t hst v ha
            · intro hnif e he
              rw [he] at h
              simp only [Bool.or_eq_true] at h
              rcases h.2 with hsif | hse
              · exact False.elim (hnif (ihSub _ ifB hsif v ha))
              · exact ihSub _ e hse v ha
        | atom b2 m2 e2 p2 i2 u2 c2 pr2 r2 a2 min2 max2 pn2 dr2 ds2 =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | not a' =>
            cases a' with
            | not a'' =>
              exact ihSub a'' _ h v (Classical.byContradiction fun hna => by
                rw [Accepts] at ha; exact ha (by rw [Accepts]; exact hna))
            | _ => simp at h
          | cond ifA thenA elseA =>
            simp only [Bool.and_eq_true] at h
            rw [Accepts] at ha
            by_cases hif : Accepts ifA v
            · cases ht : thenA with
              | none => rw [ht] at h; exact ihSub ifA _ h.1 v hif
              | some t => rw [ht] at h; exact ihSub t _ h.1 v (ha.1 hif t ht)
            · cases he : elseA with
              | none => rw [he] at h; exact ihSub (.not ifA) _ h.2 v (by rw [Accepts]; exact hif)
              | some e => rw [he] at h; exact ihSub e _ h.2 v (ha.2 hif e he)
          | pattern _ => cases h
          | patProps _ _ _ => cases h
          | atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1 =>
            have ha_orig := ha
            rw [Accepts] at ha ⊢
            obtain ⟨h1s, h1m, h1e, h1arr, h1obj⟩ := ha
            dsimp only at h
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨⟨hSc, hMu⟩, hEn⟩, hAr⟩, hOb⟩ := h
            let objImp1 :=
              !b1.types.obj || b1.enum.isSome || lenEmpty min1 max1 ||
              (max1.elim false fun m => decide (m < r1.eraseDups.length)) ||
              r1.any (fun k => schemaEmptyF fuel (atomPropSchema pr1 a1 k))
            have hNoObj : objImp1 = true → ∀ kvs, v ≠ .obj kvs := by
              intro himp kvs hkv
              subst hkv
              obtain ⟨hreq, hprops, hadd, hlen, _, _, _⟩ := h1obj kvs rfl
              simp only [objImp1, Bool.or_eq_true] at himp
              rcases himp with ((((hno | henum) | hlemp) | hmaxr) | hreqe)
              · have := h1s.1; simp [JVal.kind, Kinds.allows] at this; simp [this] at hno
              · cases he : b1.enum with
                | none => rw [he] at henum; cases henum
                | some es =>
                  obtain ⟨p, _, hp⟩ := h1s.2.2.2.2 es he
                  cases p <;> simp [Prim.toJVal] at hp
              · exact (lenEmpty_iff min1 max1).1 hlemp ⟨_, hlen⟩
              · cases hmp : max1 with
                | none => simp [hmp] at hmaxr
                | some m =>
                  simp only [hmp, Option.elim, decide_eq_true_eq] at hmaxr
                  have h1 := hlen.2 m hmp
                  have h2 := required_le_eraseDups_keys hreq
                  omega
              · rw [List.any_eq_true] at hreqe
                obtain ⟨k, hk, hemp⟩ := hreqe
                obtain ⟨x, hx⟩ := hreq k hk
                have hacc : Accepts (atomPropSchema pr1 a1 k) x := by
                  unfold atomPropSchema
                  cases hp : pr1.lookup k with
                  | some s => exact hprops k x hx s hp
                  | none =>
                    cases had : a1 with
                    | some s => exact hadd k x hx hp s had
                    | none => exact accepts_top x
                exact ihEmpty _ hemp x hacc
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · cases himp : objImp1 with
              | true =>
                change (if objImp1 = true then scalarSub b1.withoutObj b2 else scalarSub b1 b2) = true at hSc
                rw [himp] at hSc; simp only [ite_true] at hSc
                exact scalarSub_sound hSc (scalarAccepts_withoutObj h1s (hNoObj himp))
              | false =>
                change (if objImp1 = true then scalarSub b1.withoutObj b2 else scalarSub b1 b2) = true at hSc
                rw [himp] at hSc; simp only [Bool.false_eq_true, ite_false] at hSc
                exact scalarSub_sound hSc h1s
            · intro q hq; subst hq
              exact multipleOfSub_sound hMu h1s (h1m q rfl)
            · intro es2 hes2
              rw [hes2] at hEn
              cases he1 : e1 with
              | none => simp [he1] at hEn
              | some es1 =>
                rw [he1] at hEn
                rw [List.all_eq_true] at hEn
                obtain ⟨e1v, he1m, hve1⟩ := h1e es1 he1
                have := hEn e1v he1m
                rw [List.any_eq_true] at this
                obtain ⟨e2v, he2m, heq⟩ := this
                exact ⟨e2v, he2m, jsonEq_trans _ _ _ hve1 ((jsonEqB_iff e1v e2v).1 heq)⟩
            · intro xs hxs; subst hxs
              obtain ⟨h1p, h1i, h1u, h1c⟩ := h1arr xs rfl
              split at hAr
              · rename_i hae
                simp only [Bool.or_eq_true] at hae
                rcases hae with (hna | henum) | hlemp
                · have := h1s.1; simp [JVal.kind, Kinds.allows] at this; simp [this] at hna
                · cases he : b1.enum with
                  | none => simp [he] at henum
                  | some es =>
                    obtain ⟨p, _, hp⟩ := h1s.2.2.2.2 es he
                    cases p <;> simp [Prim.toJVal] at hp
                · exact False.elim ((lenEmpty_iff b1.minItems b1.maxItems).1 hlemp ⟨xs.length, h1s.2.2.2.1 xs rfl⟩)
              · simp only [Bool.and_eq_true] at hAr
                obtain ⟨⟨⟨hPref, hItems⟩, hUniq⟩, hCont⟩ := hAr
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro idx s2 hs2 x hx
                  rw [List.all_eq_true] at hPref
                  have hlt : idx < max p1.length p2.length := by
                    have : idx < p2.length := by
                      cases Nat.lt_or_ge idx p2.length with
                      | inl h => exact h
                      | inr h => rw [List.getElem?_eq_none h] at hs2; cases hs2
                    omega
                  have hsub := hPref idx (List.mem_range.2 hlt)
                  have hacc1 : Accepts (atomElemSchema p1 i1 idx) x := by
                    unfold atomElemSchema
                    cases hp1 : p1[idx]? with
                    | some s1 => simp [Option.orElse]; exact h1p idx s1 hp1 x hx
                    | none =>
                      have hge : p1.length ≤ idx := by
                        cases Nat.lt_or_ge idx p1.length with
                        | inr h => exact h
                        | inl h => rw [List.getElem?_eq_getElem h] at hp1; cases hp1
                      cases hi1 : i1 with
                      | some s1 => simp [Option.orElse]; exact h1i s1 hi1 idx x hge hx
                      | none => simp [Option.orElse]; exact accepts_top x
                  have h2 := ihSub _ _ hsub x hacc1
                  simpa [atomElemSchema, hs2, Option.orElse] using h2
                · intro s2 hs2 idx x hge hx
                  rw [hs2] at hItems
                  by_cases hlt1 : idx < p1.length
                  · rw [List.all_eq_true] at hPref
                    have hsub := hPref idx (List.mem_range.2 (by omega))
                    have hge2 : p2[idx]? = none := List.getElem?_eq_none hge
                    have hacc1 : Accepts (atomElemSchema p1 i1 idx) x := by
                      unfold atomElemSchema
                      rw [List.getElem?_eq_getElem hlt1]
                      simp only [Option.orElse, Option.getD_some]
                      exact h1p idx p1[idx] (List.getElem?_eq_getElem hlt1) x hx
                    have h2 := ihSub _ _ hsub x hacc1
                    simpa [atomElemSchema, hge2, hs2, Option.orElse] using h2
                  · have hge1 : p1.length ≤ idx := by omega
                    have hacc1 : Accepts (i1.getD Schema.top) x := by
                      cases hi1 : i1 with
                      | none => exact accepts_top x
                      | some s1 => exact h1i s1 hi1 idx x hge1 hx
                    exact ihSub _ s2 hItems x hacc1
                · intro hu2
                  rw [hu2] at hUniq
                  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hUniq
                  rcases hUniq with hu1 | hmax1
                  · exact h1u hu1
                  · cases hm1 : b1.maxItems with
                    | none => simp [hm1] at hmax1
                    | some m =>
                      simp only [hm1, decide_eq_true_eq] at hmax1
                      have := (h1s.2.2.2.1 xs rfl).2 m hm1
                      exact allUniqueJson_of_length_le_one (by omega)
                · intro bc blo bhi hc2
                  rw [hc2] at hCont
                  cases hc1 : c1 with
                  | none =>
                    rw [hc1] at hCont
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hCont
                    obtain ⟨n, hn⟩ := countSat_exists_accepts bc xs
                    refine ⟨n, hn, ?_, ?_⟩
                    · intro m hm; cases hm; omega
                    · intro m hm; rw [hCont.2] at hm; cases hm
                  | some p =>
                    obtain ⟨ac, alo, ahi⟩ := p
                    rw [hc1] at hCont
                    obtain ⟨n1, hn1, hlen1⟩ := h1c ac alo ahi hc1
                    obtain ⟨n2, hn2⟩ := countSat_exists_accepts bc xs
                    cases hbhi : bhi with
                    | none =>
                      simp only [hbhi, Option.isNone_none, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hCont
                      have hle : n1 ≤ n2 := countSat_mono (fun x _ hx => ihSub ac bc hCont.2 x hx) hn1 hn2
                      have hlo1 := hlen1.1 alo rfl
                      refine ⟨n2, hn2, ?_, ?_⟩
                      · intro m hm; cases hm; omega
                      · intro m hm; cases hm
                    | some bhm =>
                      simp only [hbhi, Option.isNone_some, Bool.false_eq_true, ite_false,
                        Bool.and_eq_true, decide_eq_true_eq] at hCont
                      obtain ⟨⟨⟨hsub12, hsub21⟩, hlo⟩, hhi⟩ := hCont
                      have heq : n1 = n2 := by
                        have hle1 := countSat_mono (fun x _ hx => ihSub ac bc hsub12 x hx) hn1 hn2
                        have hle2 := countSat_mono (fun x _ hx => ihSub bc ac hsub21 x hx) hn2 hn1
                        omega
                      subst heq
                      refine ⟨n1, hn2, ?_, ?_⟩
                      · intro m hm; cases hm; have := hlen1.1 alo rfl; omega
                      · intro m hm
                        cases hm
                        cases hahi : ahi with
                        | none => rw [hahi] at hhi; simp [lenHiSub] at hhi
                        | some ahm =>
                          rw [hahi] at hhi; simp [lenHiSub] at hhi
                          have := hlen1.2 ahm hahi; omega
            · intro kvs hkvs; subst hkvs
              obtain ⟨h1r, h1p, h1a, h1len, h1pn, h1dr, h1ds⟩ := h1obj kvs rfl
              cases himp : objImp1 with
              | true => exact False.elim (hNoObj himp kvs rfl)
              | false =>
                change (if objImp1 = true then true else _) = true at hOb
                rw [himp] at hOb; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hOb
                obtain ⟨⟨⟨⟨⟨⟨⟨hReq, hProps⟩, hAdd⟩, hMinP⟩, hMaxP⟩, hPnames⟩, hDepReq⟩, hDepSch⟩ := hOb
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro k hk
                  rw [List.all_eq_true] at hReq
                  exact h1r k (List.contains_iff_mem.1 (hReq k hk))
                · intro k x hkx s2 hs2
                  rw [List.all_eq_true] at hProps
                  have hkmem : k ∈ (pr1.map Prod.fst ++ pr2.map Prod.fst).eraseDups := by
                    rw [List.mem_eraseDups]
                    apply List.mem_append_right
                    exact (lookup_isSome_iff_mem_map_fst pr2 k).1 (by simp [hs2])
                  have hsub := hProps k hkmem
                  have hacc1 : Accepts (atomPropSchema pr1 a1 k) x := by
                    unfold atomPropSchema
                    cases hp1 : pr1.lookup k with
                    | some s1 => simp [Option.orElse]; exact h1p k x hkx s1 hp1
                    | none =>
                      cases ha1 : a1 with
                      | some s1 => simp [Option.orElse]; exact h1a k x hkx hp1 s1 ha1
                      | none => simp [Option.orElse]; exact accepts_top x
                  have h2 := ihSub _ _ hsub x hacc1
                  simpa [atomPropSchema, hs2, Option.orElse] using h2
                · intro k x hkx hnone2 s2 hs2
                  cases hp1 : pr1.lookup k with
                  | some s1 =>
                    rw [List.all_eq_true] at hProps
                    have hkmem : k ∈ (pr1.map Prod.fst ++ pr2.map Prod.fst).eraseDups := by
                      rw [List.mem_eraseDups]
                      apply List.mem_append_left
                      exact (lookup_isSome_iff_mem_map_fst pr1 k).1 (by simp [hp1])
                    have hsub := hProps k hkmem
                    have hacc1 : Accepts (atomPropSchema pr1 a1 k) x := by
                      simpa [atomPropSchema, hp1, Option.orElse] using h1p k x hkx s1 hp1
                    have h2 := ihSub _ _ hsub x hacc1
                    simpa [atomPropSchema, hnone2, hs2, Option.orElse] using h2
                  | none =>
                    rw [hs2] at hAdd
                    have hacc1 : Accepts (a1.getD Schema.top) x := by
                      cases ha1 : a1 with
                      | none => exact accepts_top x
                      | some s1 => exact h1a k x hkx hp1 s1 ha1
                    exact ihSub _ s2 hAdd x hacc1
                · constructor
                  · intro m hm
                    rw [hm] at hMinP
                    simp only [decide_eq_true_eq] at hMinP
                    have hreqLen := required_le_eraseDups_keys h1r
                    cases hmin1 : min1 with
                    | none => simp [hmin1] at hMinP; omega
                    | some m1' =>
                      simp [hmin1] at hMinP
                      have := h1len.1 m1' hmin1
                      omega
                  · intro m hm
                    cases hmax1 : max1 with
                    | none => rw [hmax1, hm] at hMaxP; simp [lenHiSub] at hMaxP
                    | some m1' =>
                      rw [hmax1, hm] at hMaxP; simp [lenHiSub] at hMaxP
                      have := h1len.2 m1' hmax1
                      omega
                · intro bp hbp k x hkx
                  rw [hbp] at hPnames
                  cases hpn1 : pn1 with
                  | some ap =>
                    rw [hpn1] at hPnames
                    exact ihSub ap bp hPnames (.str k) (h1pn ap hpn1 k x hkx)
                  | none =>
                    rw [hpn1] at hPnames
                    have hstr : Accepts (Schema.mkAtom { types := { Kinds.none with str := true } }) (.str k) := by
                      rw [Schema.mkAtom, Accepts]
                      refine ⟨⟨by simp [JVal.kind, Kinds.allows],
                        by simp, by intro _ _; exact ⟨by simp, by simp⟩, by simp, by simp⟩,
                        by simp, by simp, by simp, by simp⟩
                    exact ihSub _ bp hPnames (.str k) hstr
                · intro k brs hmem hpres r hr
                  rw [List.all_eq_true] at hDepReq
                  have hv := hDepReq (k, brs) hmem
                  simp only [Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
                    beq_iff_eq] at hv
                  rcases hv with hall | ⟨⟨k', ars⟩, hm1, hk', hcov⟩
                  · exact h1r r (List.contains_iff_mem.1 (hall r hr))
                  · cases hk'
                    exact h1dr k' ars hm1 hpres r (List.contains_iff_mem.1 (hcov r hr))
                · intro k bds hmem hpres
                  rw [List.all_eq_true] at hDepSch
                  have hv := hDepSch (k, bds) hmem
                  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
                  rcases hv with hsubAll | ⟨⟨k', ads⟩, hm1, hk', hsub⟩
                  · exact ihSub _ bds hsubAll (.obj kvs) ha_orig
                  · cases hk'
                    exact ihSub ads bds hsub (.obj kvs) (h1ds k' ads hm1 hpres)
        | pattern rx2 =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | not a' =>
            cases a' with
            | not a'' =>
              exact ihSub a'' _ h v (Classical.byContradiction fun hna => by
                rw [Accepts] at ha; exact ha (by rw [Accepts]; exact hna))
            | _ => simp at h
          | cond ifA thenA elseA =>
            simp only [Bool.and_eq_true] at h
            rw [Accepts] at ha
            by_cases hif : Accepts ifA v
            · cases ht : thenA with
              | none => rw [ht] at h; exact ihSub ifA _ h.1 v hif
              | some t => rw [ht] at h; exact ihSub t _ h.1 v (ha.1 hif t ht)
            · cases he : elseA with
              | none => rw [he] at h; exact ihSub (.not ifA) _ h.2 v (by rw [Accepts]; exact hif)
              | some e => rw [he] at h; exact ihSub e _ h.2 v (ha.2 hif e he)
          | pattern rx1 =>
            rw [Accepts] at ha ⊢
            intro t ht
            exact Regex.subsumes_sound h t.toList (ha t ht)
          | patProps _ _ _ => cases h
          | atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1 =>
            rw [Accepts] at ha
            rw [Accepts.eq_def]
            dsimp only
            intro t ht
            subst ht
            have h1s := ha.1
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
            rcases h with hnostr | henum
            · have := h1s.1; simp [JVal.kind, Kinds.allows] at this; rw [hnostr] at this; cases this
            · cases he : b1.enum with
              | none => rw [he] at henum; cases henum
              | some es =>
                rw [he] at henum
                rw [List.all_eq_true] at henum
                obtain ⟨p, hp, hpeq⟩ := h1s.2.2.2.2 es he
                have hm := henum p hp
                cases p with
                | str s =>
                  simp [Prim.toJVal] at hpeq
                  subst hpeq
                  exact (Regex.matchesB_iff rx2 s).1 hm
                | _ => simp [Prim.toJVal] at hpeq
        | patProps pats2 kk2 add2 =>
          cases a with
          | anyOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, hxa⟩ := ha
            exact ihSub x _ (h x hx) v hxa
          | oneOf xs =>
            rw [List.all_eq_true] at h
            rw [Accepts] at ha
            obtain ⟨⟨x, hx⟩, _, hxa⟩ := mem_of_countSat_pos ha
            exact ihSub x _ (h x hx) v hxa
          | allOf xs =>
            simp only [Bool.or_eq_true, List.any_eq_true] at h
            rw [Accepts] at ha
            rcases h with ⟨x, hx, hsub⟩ | hm
            · exact ihSub x _ hsub v (ha x hx)
            · cases hml : mergeAtomList xs with
              | none => simp [hml] at hm
              | some m => rw [hml] at hm; exact ihSub m _ hm v (mergeAtomList_sound hml ha)
          | not a' =>
            cases a' with
            | not a'' =>
              exact ihSub a'' _ h v (Classical.byContradiction fun hna => by
                rw [Accepts] at ha; exact ha (by rw [Accepts]; exact hna))
            | _ => simp at h
          | cond ifA thenA elseA =>
            simp only [Bool.and_eq_true] at h
            rw [Accepts] at ha
            by_cases hif : Accepts ifA v
            · cases ht : thenA with
              | none => rw [ht] at h; exact ihSub ifA _ h.1 v hif
              | some t => rw [ht] at h; exact ihSub t _ h.1 v (ha.1 hif t ht)
            · cases he : elseA with
              | none => rw [he] at h; exact ihSub (.not ifA) _ h.2 v (by rw [Accepts]; exact hif)
              | some e => rw [he] at h; exact ihSub e _ h.2 v (ha.2 hif e he)
          | pattern _ => cases h
          | patProps pats1 kk1 add1 =>
            rw [Accepts] at ha ⊢
            intro kvs hkv
            subst hkv
            obtain ⟨h1p, h1a⟩ := ha kvs rfl
            dsimp only at h
            simp only [Bool.and_eq_true] at h
            obtain ⟨hPats, hAdd⟩ := h
            constructor
            · intro k x hkx rx2 s2 hmem2 hmatch2
              rw [List.all_eq_true] at hPats
              have hp2 := hPats (rx2, s2) hmem2
              simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hp2
              rcases hp2 with ⟨⟨rx1, s1⟩, hmem1, hrxsub, hssub⟩ | ⟨⟨hkk, hp1e⟩, haddsub⟩
              · exact ihSub s1 s2 hssub x (h1p k x hkx rx1 s1 hmem1 (Regex.subsumes_sound hrxsub k.toList hmatch2))
              · have hnotkk : k ∉ kk1 := by cases kk1 <;> simp at hkk ⊢
                have hnomatch1 : ∀ rx s, (rx, s) ∈ pats1 → ¬ rx.Matches k.toList := by
                  cases pats1 <;> simp at hp1e ⊢
                cases had1 : add1 with
                | some a1 =>
                  rw [had1] at haddsub
                  exact ihSub a1 s2 haddsub x (h1a k x hkx hnotkk hnomatch1 a1 had1)
                | none =>
                  rw [had1] at haddsub
                  exact ihSub Schema.top s2 haddsub x (accepts_top x)
            · intro k x hkx hnotkk2 hnomatch2 a2 hadd2
              rw [hadd2] at hAdd
              simp only [Bool.and_eq_true] at hAdd
              obtain ⟨⟨hkkOk, hp1Ok⟩, ha1Ok⟩ := hAdd
              have hnotkk1 : k ∉ kk1 := by
                intro hmk1
                rw [List.all_eq_true] at hkkOk
                have hk := hkkOk k hmk1
                simp only [Bool.or_eq_true, List.any_eq_true] at hk
                rcases hk with hk2 | ⟨⟨rx2, s2⟩, hm2, hmb2⟩
                · exact hnotkk2 (List.contains_iff_mem.1 hk2)
                · exact hnomatch2 rx2 s2 hm2 ((Regex.matchesB_iff rx2 k).1 hmb2)
              by_cases hex1 : ∃ rx1 s1, (rx1, s1) ∈ pats1 ∧ rx1.Matches k.toList
              · obtain ⟨rx1, s1, hmem1, hmatch1⟩ := hex1
                rw [List.all_eq_true] at hp1Ok
                have hp1 := hp1Ok (rx1, s1) hmem1
                simp only [Bool.or_eq_true, List.any_eq_true] at hp1
                rcases hp1 with hsub1 | ⟨⟨rx2, s2⟩, hmem2, hrxsub⟩
                · exact ihSub s1 a2 hsub1 x (h1p k x hkx rx1 s1 hmem1 hmatch1)
                · exact False.elim (hnomatch2 rx2 s2 hmem2 (Regex.subsumes_sound hrxsub k.toList hmatch1))
              · have hnomatch1 : ∀ rx1 s1, (rx1, s1) ∈ pats1 → ¬ rx1.Matches k.toList :=
                  fun rx1 s1 hm hmt => hex1 ⟨rx1, s1, hm, hmt⟩
                cases had1 : add1 with
                | none =>
                  rw [had1] at ha1Ok
                  exact ihSub Schema.top a2 ha1Ok x (accepts_top x)
                | some a1 =>
                  rw [had1] at ha1Ok
                  exact ihSub a1 a2 ha1Ok x (h1a k x hkx hnotkk1 hnomatch1 a1 had1)
          | atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1 =>
            rw [Accepts] at ha
            rw [Accepts.eq_def]
            dsimp only
            intro kvs hkv
            subst hkv
            obtain ⟨h1s, _, _, _, h1obj⟩ := ha
            obtain ⟨_, h1p, h1a, _, _, _, _⟩ := h1obj kvs rfl
            dsimp only at h
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
            rcases h with (hnoobj | ⟨hp2e, ha2n⟩) | ⟨hPats, hAdd⟩
            · have := h1s.1; simp [JVal.kind, Kinds.allows] at this; rw [hnoobj] at this; cases this
            · constructor
              · intro _ _ _ _ _ hmem _; cases pats2 <;> simp at hp2e hmem
              · intro _ _ _ _ _ _ hadd; cases add2 <;> simp at ha2n hadd
            · constructor
              · intro k x hkx rx2 s2 hmem2 hmatch2
                rw [List.all_eq_true] at hPats
                have hp2 := hPats (rx2, s2) hmem2
                simp only [Bool.and_eq_true] at hp2
                cases hlu : pr1.lookup k with
                | some sp =>
                  have hsp := mem_of_lookup_eq_some hlu
                  rw [List.all_eq_true] at hp2
                  have hk := hp2.2 (k, sp) hsp
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hk
                  rcases hk with hnm | hsub
                  · have hmb := (Regex.matchesB_iff rx2 k).2 hmatch2
                    rw [hmb] at hnm; cases hnm
                  · exact ihSub sp s2 hsub x (h1p k x hkx sp hlu)
                | none =>
                  cases had1 : a1 with
                  | none =>
                    rw [had1] at hp2
                    exact ihSub Schema.top s2 hp2.1 x (accepts_top x)
                  | some s1 =>
                    rw [had1] at hp2
                    exact ihSub s1 s2 hp2.1 x (h1a k x hkx hlu s1 had1)
              · intro k x hkx hnotkk2 hnomatch2 a2 hadd2
                rw [hadd2] at hAdd
                simp only [Bool.and_eq_true] at hAdd
                cases hlu : pr1.lookup k with
                | some sp =>
                  have hsp := mem_of_lookup_eq_some hlu
                  rw [List.all_eq_true] at hAdd
                  have hk := hAdd.2 (k, sp) hsp
                  simp only [Bool.or_eq_true, List.any_eq_true] at hk
                  rcases hk with (hkk2 | ⟨⟨rx2, s2⟩, hm2, hmb2⟩) | hsub
                  · exact False.elim (hnotkk2 (List.contains_iff_mem.1 hkk2))
                  · exact False.elim (hnomatch2 rx2 s2 hm2 ((Regex.matchesB_iff rx2 k).1 hmb2))
                  · exact ihSub sp a2 hsub x (h1p k x hkx sp hlu)
                | none =>
                  cases had1 : a1 with
                  | none =>
                    rw [had1] at hAdd
                    exact ihSub Schema.top a2 hAdd.1 x (accepts_top x)
                  | some s1 =>
                    rw [had1] at hAdd
                    exact ihSub s1 a2 hAdd.1 x (h1a k x hkx hlu s1 had1)
    ⟨hEmpty, hDisj, hSub⟩

theorem primEnumSubsumes_sound {a b : Schema} (h : primEnumSubsumes a b = true) :
    Compatible a b := by
  intro v ha
  cases a with
  | atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1 =>
    unfold primEnumSubsumes at h
    cases heq : b1.enum with
    | none => simp [heq] at h
    | some ps =>
      simp only [heq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      have hvalA : validate (.atom b1 m1 e1 p1 i1 u1 c1 pr1 r1 a1 min1 max1 pn1 dr1 ds1) v = true :=
        (validate_iff _ _).2 ha
      rw [Accepts] at ha
      obtain ⟨p, hp, hv⟩ := ha.1.2.2.2.2 ps heq
      subst hv
      rcases h p hp with hna | hvb
      · rw [hvalA] at hna; cases hna
      · exact (validate_iff b p.toJVal).1 hvb
  | _ => simp [primEnumSubsumes] at h

/-- Soundness of `subsumes`: if `subsumes a b = true`, every value accepted by `a`
is accepted by `b`. -/
theorem subsumes_sound {a b : Schema} (h : subsumes a b = true) : Compatible a b := by
  unfold subsumes at h
  simp only [Bool.or_eq_true] at h
  rcases h with hp | hs
  · exact primEnumSubsumes_sound hp
  · exact (subsumesF_sound_all (a.nodeCount + b.nodeCount + 32)).2.2 a b hs

end SchemaFits
