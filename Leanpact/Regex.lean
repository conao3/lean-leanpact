import Leanpact.UnicodeLetter

/-!
# Verified regular expressions (Brzozowski derivatives)

Defines an ECMA-262 regular-language subset (`Regex`), an independent logical
specification `Regex.Matches`, an executable Brzozowski-derivative matcher
`Regex.matchesB` with `Regex.matchesB_iff`, a sound structural subsumption test
`Regex.subsumes` with `Regex.subsumes_sound`, and constructive string sampling
for counterexample generation.
-/

namespace Leanpact

/-- ECMA-262 line terminators excluded by `.`. -/
def isLineTerminator (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 0x2028 || c.toNat == 0x2029

/-- Whether character `c` falls in any inclusive `[lo, hi]` range in `ranges`. -/
def inCharRanges (ranges : List (Char × Char)) (c : Char) : Bool :=
  ranges.any fun (lo, hi) => decide (lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat)

/-- Character class matching (positive or negated). -/
def charClassMatch (neg : Bool) (ranges : List (Char × Char)) (c : Char) : Bool :=
  if neg then !inCharRanges ranges c else inCharRanges ranges c

/-- Verified regular expression AST over Unicode scalar values (`Char`). -/
inductive Regex where
  | empty
  | eps
  | anyAll
  | anyDot
  | char (c : Char)
  | charClass (neg : Bool) (ranges : List (Char × Char))
  | seq (r1 r2 : Regex)
  | alt (r1 r2 : Regex)
  | star (r : Regex)
  deriving Repr, DecidableEq

/-- Independent logical specification of regular-language membership. -/
inductive Regex.Matches : Regex → List Char → Prop where
  | eps : Regex.Matches .eps []
  | anyAll (c : Char) : Regex.Matches .anyAll [c]
  | anyDot (c : Char) (h : isLineTerminator c = false) : Regex.Matches .anyDot [c]
  | char (c : Char) : Regex.Matches (.char c) [c]
  | charClass (neg : Bool) (ranges : List (Char × Char)) (c : Char)
      (h : charClassMatch neg ranges c = true) :
      Regex.Matches (.charClass neg ranges) [c]
  | seq {r1 r2 : Regex} {u v : List Char}
      (h1 : Regex.Matches r1 u) (h2 : Regex.Matches r2 v) :
      Regex.Matches (.seq r1 r2) (u ++ v)
  | altL {r1 r2 : Regex} {cs : List Char}
      (h : Regex.Matches r1 cs) : Regex.Matches (.alt r1 r2) cs
  | altR {r1 r2 : Regex} {cs : List Char}
      (h : Regex.Matches r2 cs) : Regex.Matches (.alt r1 r2) cs
  | starNil (r : Regex) : Regex.Matches (.star r) []
  | starCons {r : Regex} {u v : List Char}
      (hu : Regex.Matches r u) (hv : Regex.Matches (.star r) v) :
      Regex.Matches (.star r) (u ++ v)

/-- Whether `r` accepts the empty string `[]`. -/
def Regex.nullable : Regex → Bool
  | .empty => false
  | .eps => true
  | .anyAll => false
  | .anyDot => false
  | .char _ => false
  | .charClass _ _ => false
  | .seq r1 r2 => r1.nullable && r2.nullable
  | .alt r1 r2 => r1.nullable || r2.nullable
  | .star _ => true

/-- Smart concatenation constructor preserving language equivalence. -/
def Regex.mkSeq : Regex → Regex → Regex
  | .empty, _ => .empty
  | _, .empty => .empty
  | .eps, r => r
  | r, .eps => r
  | r1, r2 => .seq r1 r2

/-- Smart alternation constructor preserving language equivalence. -/
def Regex.mkAlt : Regex → Regex → Regex
  | .empty, r => r
  | r, .empty => r
  | r1, r2 => if r1 == r2 then r1 else .alt r1 r2

/-- Brzozowski derivative of `r` with respect to character `c`. -/
def Regex.deriv (c : Char) : Regex → Regex
  | .empty => .empty
  | .eps => .empty
  | .anyAll => .eps
  | .anyDot => if isLineTerminator c then .empty else .eps
  | .char c' => if c == c' then .eps else .empty
  | .charClass neg ranges => if charClassMatch neg ranges c then .eps else .empty
  | .seq r1 r2 =>
    let d1 := Regex.mkSeq (r1.deriv c) r2
    if r1.nullable then Regex.mkAlt d1 (r2.deriv c) else d1
  | .alt r1 r2 => Regex.mkAlt (r1.deriv c) (r2.deriv c)
  | .star r => Regex.mkSeq (r.deriv c) (.star r)

/-- Executable derivative matcher over a list of characters. -/
def Regex.matchesChars (r : Regex) : List Char → Bool
  | [] => r.nullable
  | c :: cs => (r.deriv c).matchesChars cs

/-- Executable regex matcher over a `String`. -/
def Regex.matchesB (r : Regex) (s : String) : Bool :=
  r.matchesChars s.toList

/-! ## Correctness of `nullable`, `deriv`, and `matchesB` -/

theorem Regex.mkSeq_iff (r1 r2 : Regex) (cs : List Char) :
    (Regex.mkSeq r1 r2).Matches cs ↔ Regex.Matches (.seq r1 r2) cs := by
  unfold Regex.mkSeq
  split
  · constructor
    · intro h; cases h
    · intro h; cases h with | seq h1 _ => cases h1
  · constructor
    · intro h; cases h
    · intro h; cases h with | seq _ h2 => cases h2
  · constructor
    · intro h; simpa using Regex.Matches.seq Regex.Matches.eps h
    · intro h; cases h with | seq h1 h2 => cases h1; simpa using h2
  · constructor
    · intro h; simpa using Regex.Matches.seq h Regex.Matches.eps
    · intro h; cases h with | seq h1 h2 => cases h2; simpa using h1
  · exact Iff.rfl

theorem Regex.mkAlt_iff (r1 r2 : Regex) (cs : List Char) :
    (Regex.mkAlt r1 r2).Matches cs ↔ Regex.Matches (.alt r1 r2) cs := by
  unfold Regex.mkAlt
  split
  · constructor
    · intro h; exact .altR h
    · intro h; cases h with | altL h1 => cases h1 | altR h2 => exact h2
  · constructor
    · intro h; exact .altL h
    · intro h; cases h with | altL h1 => exact h1 | altR h2 => cases h2
  · cases heq : (r1 == r2) with
    | true =>
      have hEq : r1 = r2 := beq_iff_eq.1 heq
      simp only [ite_true]
      constructor
      · intro h; exact .altL h
      · intro h; cases h with | altL h1 => exact h1 | altR h2 => exact hEq ▸ h2
    | false =>
      simp only [Bool.false_eq_true, ite_false]

theorem Regex.nullable_iff (r : Regex) : r.nullable = true ↔ r.Matches [] := by
  induction r with
  | empty => constructor <;> intro h <;> cases h
  | eps => exact ⟨fun _ => .eps, fun _ => rfl⟩
  | anyAll => constructor <;> intro h <;> cases h
  | anyDot => constructor <;> intro h <;> cases h
  | char c => constructor <;> intro h <;> cases h
  | charClass neg ranges => constructor <;> intro h <;> cases h
  | seq r1 r2 ih1 ih2 =>
    simp only [Regex.nullable, Bool.and_eq_true]
    constructor
    · intro ⟨h1, h2⟩
      simpa using Regex.Matches.seq (ih1.1 h1) (ih2.1 h2)
    · intro h
      generalize hw : ([] : List Char) = w at h
      cases h with
      | seq h1 h2 =>
        have ⟨hu, hv⟩ := List.append_eq_nil_iff.1 hw.symm
        subst hu; subst hv
        exact ⟨ih1.2 h1, ih2.2 h2⟩
  | alt r1 r2 ih1 ih2 =>
    simp only [Regex.nullable, Bool.or_eq_true]
    constructor
    · rintro (h1 | h2)
      · exact .altL (ih1.1 h1)
      · exact .altR (ih2.1 h2)
    · intro h
      cases h with
      | altL h1 => exact Or.inl (ih1.2 h1)
      | altR h2 => exact Or.inr (ih2.2 h2)
  | star r _ => exact ⟨fun _ => .starNil r, fun _ => rfl⟩

private theorem matches_star_cons_aux {r : Regex} {c : Char} {cs : List Char}
    (h : Regex.Matches (.star r) (c :: cs)) :
    ∃ u v, Regex.Matches r (c :: u) ∧ Regex.Matches (.star r) v ∧ u ++ v = cs := by
  generalize hr : Regex.star r = rs at h
  generalize heq : c :: cs = w at h
  induction h with
  | starNil => cases heq
  | @starCons r' u v hu hv _ ihv =>
    cases hr
    cases u with
    | nil =>
      simp only [List.nil_append] at heq
      exact ihv rfl heq
    | cons a u' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨u', v, hu, hv, rfl⟩
  | _ => cases hr

theorem Regex.deriv_iff (r : Regex) (c : Char) (cs : List Char) :
    (r.deriv c).Matches cs ↔ r.Matches (c :: cs) := by
  induction r generalizing cs with
  | empty =>
    constructor <;> intro h <;> cases h
  | eps =>
    constructor <;> intro h <;> cases h
  | anyAll =>
    simp only [Regex.deriv]
    constructor
    · intro h; cases h; exact .anyAll c
    · intro h; cases h; exact .eps
  | anyDot =>
    simp only [Regex.deriv]
    cases ht : isLineTerminator c with
    | true =>
      simp only [ite_true]
      constructor
      · intro h; cases h
      · intro h; cases h with | anyDot _ hf => rw [ht] at hf; cases hf
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h; cases h; exact .anyDot c ht
      · intro h; cases h; exact .eps
  | char c' =>
    simp only [Regex.deriv]
    cases heq : (c == c') with
    | true =>
      have := beq_iff_eq.1 heq; subst this
      simp only [ite_true]
      constructor
      · intro h; cases h; exact .char c
      · intro h; cases h; exact .eps
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h; cases h
      · intro h; cases h; simp at heq
  | charClass neg ranges =>
    simp only [Regex.deriv]
    cases hm : charClassMatch neg ranges c with
    | true =>
      simp only [ite_true]
      constructor
      · intro h; cases h; exact .charClass neg ranges c hm
      · intro h; cases h; exact .eps
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h; cases h
      · intro h; cases h with | charClass _ _ _ h' => rw [hm] at h'; cases h'
  | seq r1 r2 ih1 ih2 =>
    simp only [Regex.deriv]
    cases hn : r1.nullable with
    | true =>
      simp only [ite_true, Regex.mkAlt_iff]
      constructor
      · intro h
        cases h with
        | altL h1 =>
          rw [Regex.mkSeq_iff] at h1
          cases h1 with
          | seq ha hb =>
            have ha' := (ih1 _).1 ha
            exact Regex.Matches.seq ha' hb
        | altR h2 =>
          have h1 := (Regex.nullable_iff r1).1 hn
          have h2' := (ih2 cs).1 h2
          simpa using Regex.Matches.seq h1 h2'
      · intro h
        generalize hw : c :: cs = w at h
        cases h with
        | @seq _ _ u v h1 h2 =>
          cases u with
          | nil =>
            simp only [List.nil_append] at hw
            subst hw
            exact .altR ((ih2 cs).2 h2)
          | cons a u' =>
            simp only [List.cons_append, List.cons.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            exact .altL ((Regex.mkSeq_iff ..).2 (Regex.Matches.seq ((ih1 u').2 h1) h2))
    | false =>
      simp only [Bool.false_eq_true, ite_false, Regex.mkSeq_iff]
      constructor
      · intro h
        cases h with
        | seq ha hb => exact Regex.Matches.seq ((ih1 _).1 ha) hb
      · intro h
        generalize hw : c :: cs = w at h
        cases h with
        | @seq _ _ u v h1 h2 =>
          cases u with
          | nil =>
            have := (Regex.nullable_iff r1).2 h1
            rw [hn] at this; cases this
          | cons a u' =>
            simp only [List.cons_append, List.cons.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            exact Regex.Matches.seq ((ih1 u').2 h1) h2
  | alt r1 r2 ih1 ih2 =>
    simp only [Regex.deriv, Regex.mkAlt_iff]
    constructor
    · intro h
      cases h with
      | altL h1 => exact .altL ((ih1 cs).1 h1)
      | altR h2 => exact .altR ((ih2 cs).1 h2)
    · intro h
      cases h with
      | altL h1 => exact .altL ((ih1 cs).2 h1)
      | altR h2 => exact .altR ((ih2 cs).2 h2)
  | star r ih =>
    simp only [Regex.deriv, Regex.mkSeq_iff]
    constructor
    · intro h
      cases h with
      | seq h1 h2 => exact Regex.Matches.starCons ((ih _).1 h1) h2
    · intro h
      obtain ⟨u, v, hu, hv, rfl⟩ := matches_star_cons_aux h
      exact Regex.Matches.seq ((ih u).2 hu) hv

theorem Regex.matchesChars_iff (r : Regex) (cs : List Char) :
    r.matchesChars cs = true ↔ r.Matches cs := by
  induction cs generalizing r with
  | nil => exact Regex.nullable_iff r
  | cons c cs ih =>
    simp only [Regex.matchesChars]
    exact (ih (r.deriv c)).trans (Regex.deriv_iff r c cs)

theorem Regex.matchesB_iff (r : Regex) (s : String) :
    r.matchesB s = true ↔ r.Matches s.toList :=
  Regex.matchesChars_iff r s.toList

/-! ## Sound structural subsumption for `Regex` -/

/-- Check if every range `(lo, hi)` in `rs1` is covered by some range in `rs2`. -/
def rangesSubset (rs1 rs2 : List (Char × Char)) : Bool :=
  rs1.all fun (lo1, hi1) =>
    decide (hi1.toNat < lo1.toNat) ||
    rs2.any fun (lo2, hi2) => decide (lo2.toNat ≤ lo1.toNat && hi1.toNat ≤ hi2.toNat)

theorem rangesSubset_sound {rs1 rs2 : List (Char × Char)} {c : Char}
    (hsub : rangesSubset rs1 rs2 = true) (h1 : inCharRanges rs1 c = true) :
    inCharRanges rs2 c = true := by
  unfold inCharRanges at h1 ⊢
  rw [List.any_eq_true] at h1 ⊢
  obtain ⟨⟨lo1, hi1⟩, hm1, hc1⟩ := h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
  unfold rangesSubset at hsub
  rw [List.all_eq_true] at hsub
  have hs := hsub (lo1, hi1) hm1
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hs
  rcases hs with hemp | ⟨⟨lo2, hi2⟩, hm2, hcov⟩
  · omega
  · dsimp only at hcov
    exact ⟨(lo2, hi2), hm2, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

/-- Sound structural regex inclusion check: `Regex.subsumes r1 r2 = true` implies
`∀ cs, r1.Matches cs → r2.Matches cs`. -/
def Regex.subsumesF : Nat → Regex → Regex → Bool
  | 0, r1, r2 => r1 == r2
  | fuel + 1, r1, r2 =>
    if r1 == r2 then true
    else if (match r2 with
      | .seq b1 b2 =>
        (b1.nullable && Regex.subsumesF fuel r1 b2) ||
        (b2.nullable && Regex.subsumesF fuel r1 b1)
      | _ => false) then true
    else
      match r1, r2 with
      | .empty, _ => true
      | _, .star .anyAll => true
      | .alt a b, _ => Regex.subsumesF fuel a r2 && Regex.subsumesF fuel b r2
      | _, .alt a b => Regex.subsumesF fuel r1 a || Regex.subsumesF fuel r1 b
      | .anyDot, .anyAll => true
      | .char _, .anyAll => true
      | .char c, .anyDot => !isLineTerminator c
      | .char c, .charClass neg rs => charClassMatch neg rs c
      | .charClass _ _, .anyAll => true
      | .charClass false rs1, .charClass false rs2 => rangesSubset rs1 rs2
      | .charClass true rs1, .charClass true rs2 => rangesSubset rs2 rs1
      | .seq a1 a2, .seq b1 b2 =>
        (Regex.subsumesF fuel a1 b1 && Regex.subsumesF fuel a2 b2) ||
        (match b1 with | .star .anyAll => Regex.subsumesF fuel a2 (.seq (.star .anyAll) b2) | _ => false) ||
        (match b2 with | .star .anyAll => Regex.subsumesF fuel a1 b1 | _ => false)
      | .eps, .star _ => true
      | .star a, .star b => Regex.subsumesF fuel a b
      | a, .star b => Regex.subsumesF fuel a b
      | _, _ => false

/-- Top-level sound regex subsumption test. -/
def Regex.subsumes (r1 r2 : Regex) : Bool :=
  Regex.subsumesF 32 r1 r2

private theorem matches_star_anyAll (cs : List Char) : Regex.Matches (.star .anyAll) cs := by
  induction cs with
  | nil => exact .starNil .anyAll
  | cons c cs ih => exact Regex.Matches.starCons (Regex.Matches.anyAll c) ih

private theorem matches_star_mono {a b : Regex} (h : ∀ cs, a.Matches cs → b.Matches cs)
    {cs : List Char} (ha : Regex.Matches (.star a) cs) : Regex.Matches (.star b) cs := by
  generalize heq : Regex.star a = r at ha
  induction ha with
  | starNil => cases heq; exact .starNil b
  | starCons hu _ _ ihv => cases heq; exact .starCons (h _ hu) (ihv rfl)
  | _ => cases heq

theorem Regex.subsumesF_sound (fuel : Nat) (r1 r2 : Regex)
    (h : Regex.subsumesF fuel r1 r2 = true) (cs : List Char) (h1 : r1.Matches cs) :
    r2.Matches cs := by
  induction fuel generalizing r1 r2 cs with
  | zero =>
    unfold Regex.subsumesF at h
    have := beq_iff_eq.1 h; subst this; exact h1
  | succ fuel ih =>
    unfold Regex.subsumesF at h
    cases heq : (r1 == r2) with
    | true =>
      have := beq_iff_eq.1 heq; subst this; exact h1
    | false =>
      simp only [heq, Bool.false_eq_true, ite_false] at h
      cases hnull : (match r2 with
        | .seq b1 b2 =>
          (b1.nullable && Regex.subsumesF fuel r1 b2) ||
          (b2.nullable && Regex.subsumesF fuel r1 b1)
        | _ => false) with
      | true =>
        cases r2 with
        | seq b1 b2 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hnull
          rcases hnull with ⟨hn1, hs2⟩ | ⟨hn2, hs1⟩
          · simpa using Regex.Matches.seq ((Regex.nullable_iff b1).1 hn1) (ih r1 b2 hs2 cs h1)
          · simpa using Regex.Matches.seq (ih r1 b1 hs1 cs h1) ((Regex.nullable_iff b2).1 hn2)
        | _ => cases hnull
      | false =>
        simp only [hnull, Bool.false_eq_true, ite_false] at h
        cases r1 with
      | empty => cases h1
      | alt a b =>
        cases r2 with
        | star s =>
          cases s with
          | anyAll => exact matches_star_anyAll cs
          | _ =>
            simp only [Bool.and_eq_true] at h
            cases h1 with
            | altL ha => exact ih a _ h.1 cs ha
            | altR hb => exact ih b _ h.2 cs hb
        | _ =>
          simp only [Bool.and_eq_true] at h
          cases h1 with
          | altL ha => exact ih a _ h.1 cs ha
          | altR hb => exact ih b _ h.2 cs hb
      | eps =>
        cases r2 with
        | alt a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with ha | hb
          · exact .altL (ih .eps a ha cs h1)
          · exact .altR (ih .eps b hb cs h1)
        | star s => cases h1; exact .starNil s
        | _ => simp at h
      | anyAll =>
        cases r2 with
        | alt a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with ha | hb
          · exact .altL (ih .anyAll a ha cs h1)
          · exact .altR (ih .anyAll b hb cs h1)
        | star s =>
          cases s with
          | anyAll => exact matches_star_anyAll cs
          | _ =>
            have hs := ih .anyAll _ h cs h1
            simpa using Regex.Matches.starCons hs (.starNil _)
        | _ => simp at h
      | anyDot =>
        cases r2 with
        | anyAll => cases h1; exact .anyAll _
        | alt a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with ha | hb
          · exact .altL (ih .anyDot a ha cs h1)
          · exact .altR (ih .anyDot b hb cs h1)
        | star s =>
          cases s with
          | anyAll => exact matches_star_anyAll cs
          | _ =>
            have hs := ih .anyDot _ h cs h1
            simpa using Regex.Matches.starCons hs (.starNil _)
        | _ => simp at h
      | char c =>
        cases r2 with
        | anyAll => cases h1; exact .anyAll c
        | anyDot =>
          cases h1
          simp only [Bool.not_eq_true'] at h
          exact .anyDot c h
        | charClass neg rs =>
          cases h1
          exact .charClass neg rs c h
        | alt a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with ha | hb
          · exact .altL (ih (.char c) a ha cs h1)
          · exact .altR (ih (.char c) b hb cs h1)
        | star s =>
          cases s with
          | anyAll => exact matches_star_anyAll cs
          | _ =>
            have hs := ih (.char c) _ h cs h1
            simpa using Regex.Matches.starCons hs (.starNil _)
        | _ => simp at h
      | charClass neg1 rs1 =>
        cases r2 with
        | anyAll => cases h1; exact .anyAll _
        | charClass neg2 rs2 =>
          cases neg1 <;> cases neg2
          · cases h1 with
            | charClass _ _ c hc =>
              simp only [charClassMatch, Bool.false_eq_true, ite_false] at hc
              exact .charClass false rs2 c (by
                simp only [charClassMatch, Bool.false_eq_true, ite_false]
                exact rangesSubset_sound h hc)
          · simp at h
          · simp at h
          · cases h1 with
            | charClass _ _ c hc =>
              simp only [charClassMatch, ite_true, Bool.not_eq_true'] at hc
              exact .charClass true rs2 c (by
                simp only [charClassMatch, ite_true, Bool.not_eq_true']
                cases h2 : inCharRanges rs2 c with
                | false => rfl
                | true =>
                  have := rangesSubset_sound h h2
                  rw [hc] at this; cases this)
        | alt a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with ha | hb
          · exact .altL (ih (.charClass neg1 rs1) a ha cs h1)
          · exact .altR (ih (.charClass neg1 rs1) b hb cs h1)
        | star s =>
          cases s with
          | anyAll => exact matches_star_anyAll cs
          | _ =>
            have hs := ih (.charClass neg1 rs1) _ h cs h1
            simpa using Regex.Matches.starCons hs (.starNil _)
        | _ => simp at h
      | seq a1 a2 =>
        cases r2 with
        | seq b1 b2 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          cases h1 with
          | @seq _ _ u1 _ ha hb =>
            rcases h with (⟨h1', h2'⟩ | hb1) | hb2
            · exact .seq (ih a1 b1 h1' _ ha) (ih a2 b2 h2' _ hb)
            · cases b1 with
              | star s =>
                cases s with
                | anyAll =>
                  have hrec := ih a2 (.seq (.star .anyAll) b2) hb1 _ hb
                  cases hrec with
                  | @seq _ _ u2 _ _ hq =>
                    have hpre : Regex.Matches (.star .anyAll) (u1 ++ u2) := matches_star_anyAll (u1 ++ u2)
                    simpa [List.append_assoc] using Regex.Matches.seq hpre hq
                | _ => cases hb1
              | _ => cases hb1
            · cases b2 with
              | star s =>
                cases s with
                | anyAll => exact .seq (ih a1 b1 hb2 _ ha) (matches_star_anyAll _)
                | _ => cases hb2
              | _ => cases hb2
        | alt a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with ha | hb
          · exact .altL (ih (.seq a1 a2) a ha cs h1)
          · exact .altR (ih (.seq a1 a2) b hb cs h1)
        | star s =>
          cases s with
          | anyAll => exact matches_star_anyAll cs
          | _ =>
            have hs := ih (.seq a1 a2) _ h cs h1
            simpa using Regex.Matches.starCons hs (.starNil _)
        | _ => simp at h
      | star a =>
        cases r2 with
        | alt x y =>
          simp only [Bool.or_eq_true] at h
          rcases h with hx | hy
          · exact .altL (ih (.star a) x hx cs h1)
          · exact .altR (ih (.star a) y hy cs h1)
        | star b =>
          cases b with
          | anyAll => exact matches_star_anyAll cs
          | _ => exact matches_star_mono (fun u hu => ih a _ h u hu) h1
        | _ => simp at h

theorem Regex.subsumes_sound {r1 r2 : Regex} (h : Regex.subsumes r1 r2 = true) :
    ∀ cs, r1.Matches cs → r2.Matches cs :=
  Regex.subsumesF_sound 32 r1 r2 h

/-! ## Constructive string sampling from a `Regex` -/

/-- Generate a small list of candidate strings matching `r` (for counterexample generation). -/
def Regex.sampleStrings : Nat → Regex → List String
  | 0, _ => []
  | _, .empty => []
  | _, .eps => [""]
  | _, .anyAll => ["a", "0", " "]
  | _, .anyDot => ["a", "0", "_"]
  | _, .char c => [String.singleton c]
  | _, .charClass false rs =>
    let picks := rs.filterMap fun (lo, hi) =>
      if lo.toNat ≤ hi.toNat then some (String.singleton lo) else none
    picks.eraseDups.take 4
  | _, .charClass true rs =>
    let probes := ['a', 'b', '0', '1', '_', '-', ' ', '!', 'Z']
    (probes.filter (fun c => charClassMatch true rs c)).map String.singleton |>.take 4
  | fuel + 1, .seq r1 r2 =>
    let s1 := (r1.sampleStrings fuel).take 3
    let s2 := (r2.sampleStrings fuel).take 3
    (s1.flatMap fun a => s2.map fun b => a ++ b).eraseDups.take 6
  | fuel + 1, .alt r1 r2 =>
    ((r1.sampleStrings fuel).take 4 ++ (r2.sampleStrings fuel).take 4).eraseDups.take 6
  | fuel + 1, .star r =>
    let one := (r.sampleStrings fuel).take 2
    let two := one.map fun s => s ++ s
    ([""] ++ one ++ two).eraseDups.take 5

/-! ## Conservative ECMA-262 regex parser (returns `none` on unsupported features) -/

/-- Predefined ECMA-262 character class ranges. -/
def digitRanges : List (Char × Char) := [('0', '9')]
def wordRanges : List (Char × Char) := [('0', '9'), ('A', 'Z'), ('a', 'z'), ('_', '_')]

/-- Exact ECMA-262 `WhiteSpace ∪ LineTerminator` (25 Unicode scalar values):
`\t` (0x09), `\n` (0x0A), `\v` (0x0B), `\f` (0x0C), `\r` (0x0D), `' '` (0x20),
NBSP (0xA0), `Zs` (`0x1680`, `0x2000..0x200A`, `0x202F`, `0x205F`, `0x3000`),
LS/PS (`0x2028..0x2029`), and BOM/ZWNBSP (`0xFEFF`). -/
def spaceRanges : List (Char × Char) :=
  [ (Char.ofNat 0x0009, Char.ofNat 0x000D)
  , (Char.ofNat 0x0020, Char.ofNat 0x0020)
  , (Char.ofNat 0x00A0, Char.ofNat 0x00A0)
  , (Char.ofNat 0x1680, Char.ofNat 0x1680)
  , (Char.ofNat 0x2000, Char.ofNat 0x200A)
  , (Char.ofNat 0x2028, Char.ofNat 0x2029)
  , (Char.ofNat 0x202F, Char.ofNat 0x202F)
  , (Char.ofNat 0x205F, Char.ofNat 0x205F)
  , (Char.ofNat 0x3000, Char.ofNat 0x3000)
  , (Char.ofNat 0xFEFF, Char.ofNat 0xFEFF) ]

/-- AST node count of a `Regex`, used to enforce a total expansion budget for
nested quantifiers. -/
def Regex.size : Regex → Nat
  | .seq r1 r2 => 1 + r1.size + r2.size
  | .alt r1 r2 => 1 + r1.size + r2.size
  | .star r => 1 + r.size
  | _ => 1

/-- Repeat a regex `n` times. -/
def Regex.repeatN (r : Regex) : Nat → Regex
  | 0 => .eps
  | 1 => r
  | n + 1 => Regex.mkSeq r (r.repeatN n)

/-- Repeat a regex `0..k` times (`r?` repeated `k` times). -/
def Regex.repeatUpTo (r : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => Regex.mkAlt .eps (Regex.mkSeq r (r.repeatUpTo n))

/-- Maximum single quantifier bound `{n,m}` expanded. -/
def maxQuantifierRepeat : Nat := 64

/-- Maximum total AST node count allowed for a parsed regex (guards nested
quantifiers such as `((a{10}){10}){10}`). -/
def maxRegexNodes : Nat := 1024

/-- ECMA-262 SyntaxCharacter plus `/` (safe identity escapes outside classes). -/
def isEcmaSyntaxEscape (c : Char) : Bool :=
  c == '^' || c == '$' || c == '\\' || c == '.' || c == '*' || c == '+' ||
  c == '?' || c == '(' || c == ')' || c == '[' || c == ']' || c == '{' ||
  c == '}' || c == '|' || c == '/'

private def readHex : Nat → List Char → Nat → Option (Nat × List Char)
  | 0, cs, n => some (n, cs)
  | _ + 1, [], _ => none
  | k + 1, c :: cs, n => do
    let d ←
      if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
      else none
    readHex k cs (16 * n + d)

/-- Fixed-width ECMA escapes denote one scalar, including paired UTF-16 escapes. -/
private def hexEscape (kind : Char) (cs : List Char) : Option (Char × List Char) := do
  let (n, rest) ← readHex (if kind == 'x' then 2 else 4) cs 0
  if 0xd800 ≤ n && n ≤ 0xdbff then
    let '\\' :: 'u' :: tail := rest | none
    let (low, after) ← readHex 4 tail 0
    guard (0xdc00 ≤ low && low ≤ 0xdfff)
    return (Char.ofNat (0x10000 + (n - 0xd800) * 1024 + (low - 0xdc00)), after)
  guard (n < 0xdc00 || n > 0xdfff)
  return (Char.ofNat n, rest)

inductive Regex.ParseError where
  | unsupported
  | limit

private def supported {α : Type} : Option α → Except Regex.ParseError α
  | some x => .ok x
  | none => .error .unsupported

/-- Preserve the distinction between unsupported syntax and expansion limits. -/
def Regex.parseEcma (pat : String) : Except ParseError Regex := do
  -- Split top-level alternation `|` at paren/bracket depth 0 so `^a$|^b$` works accurately.
  let branches ← supported (splitTopAlt pat.toList)
  let parsed ← branches.mapM parseBranch
  let combined :=
    match parsed with
    | [] => .eps
    | b :: bs => bs.foldl Regex.mkAlt b
  if combined.size > maxRegexNodes then .error .limit
  else .ok combined
where
  splitTopAlt (cs : List Char) : Option (List (List Char)) :=
    go cs 0 false [] []
  go : List Char → Nat → Bool → List Char → List (List Char) → Option (List (List Char))
    | [], depth, inCls, cur, acc =>
      if depth != 0 || inCls then none
      else some (acc ++ [cur.reverse])
    | '\\' :: c :: rest, depth, inCls, cur, acc =>
      go rest depth inCls (c :: '\\' :: cur) acc
    | '\\' :: [], _, _, _, _ => none
    | '[' :: rest, depth, false, cur, acc =>
      go rest depth true ('[' :: cur) acc
    | ']' :: rest, depth, true, cur, acc =>
      go rest depth false (']' :: cur) acc
    | '(' :: rest, depth, false, cur, acc =>
      go rest (depth + 1) false ('(' :: cur) acc
    | ')' :: rest, depth, false, cur, acc =>
      if depth == 0 then none
      else go rest (depth - 1) false (')' :: cur) acc
    | '|' :: rest, 0, false, cur, acc =>
      go rest 0 false [] (acc ++ [cur.reverse])
    | c :: rest, depth, inCls, cur, acc =>
      go rest depth inCls (c :: cur) acc

  parseBranch (cs : List Char) : Except ParseError Regex := do
    let (ancStart, rest1) :=
      match cs with
      | '^' :: tl => (true, tl)
      | _ => (false, cs)
    let (ancEnd, body) :=
      match rest1.reverse with
      | '$' :: revTl =>
        -- Check `$` is not escaped by an odd number of preceding backslashes
        let bsCount := (revTl.takeWhile (· == '\\')).length
        if bsCount % 2 == 0 then (true, revTl.reverse) else (false, rest1)
      | _ => (false, rest1)
    let (core, rem) ← parseAlt (body.length * 4 + 16) body
    if !rem.isEmpty then .error .unsupported
    let withEnd := if ancEnd then core else Regex.mkSeq core (.star .anyAll)
    let withBoth := if ancStart then withEnd else Regex.mkSeq (.star .anyAll) withEnd
    .ok withBoth

  parseAlt : Nat → List Char → Except ParseError (Regex × List Char)
    | 0, _ => .error .unsupported
    | fuel + 1, cs => do
      let (first, rest) ← parseSeq fuel cs
      match rest with
      | '|' :: tl =>
        let (second, rest2) ← parseAlt fuel tl
        .ok (Regex.mkAlt first second, rest2)
      | _ => .ok (first, rest)

  parseSeq : Nat → List Char → Except ParseError (Regex × List Char)
    | 0, _ => .error .unsupported
    | fuel + 1, cs =>
      match cs with
      | [] => .ok (.eps, [])
      | ')' :: _ | '|' :: _ => .ok (.eps, cs)
      | _ => do
        let (atom, rest1) ← parseQuant fuel cs
        let (tail, rest2) ← parseSeq fuel rest1
        .ok (Regex.mkSeq atom tail, rest2)

  parseQuant : Nat → List Char → Except ParseError (Regex × List Char)
    | 0, _ => .error .unsupported
    | fuel + 1, cs => do
      let (atom, rest) ← parseAtom fuel cs
      let sz := atom.size
      if sz > maxRegexNodes then .error .limit
      else
        match rest with
        | '*' :: '?' :: tl => .ok (.star atom, tl) -- non-greedy has same language membership
        | '*' :: tl => .ok (.star atom, tl)
        | '+' :: '?' :: tl =>
          if 2 * sz + 2 > maxRegexNodes then .error .limit
          else .ok (Regex.mkSeq atom (.star atom), tl)
        | '+' :: tl =>
          if 2 * sz + 2 > maxRegexNodes then .error .limit
          else .ok (Regex.mkSeq atom (.star atom), tl)
        | '?' :: '?' :: tl => .ok (Regex.mkAlt .eps atom, tl)
        | '?' :: tl => .ok (Regex.mkAlt .eps atom, tl)
        | '{' :: tl =>
          let (lo, hi?, afterBrace) ← supported (parseBraceQuant tl)
          if lo > maxQuantifierRepeat then .error .limit
          else
            let afterLazy := match afterBrace with | '?' :: r => r | r => r
            match hi? with
            | none =>
              -- `{lo,}`
              if (lo + 1) * (sz + 1) + 2 > maxRegexNodes then .error .limit
              else .ok (Regex.mkSeq (atom.repeatN lo) (.star atom), afterLazy)
            | some hi =>
              if hi < lo then .error .unsupported
              else if hi > maxQuantifierRepeat then .error .limit
              else if hi * (sz + 2) + 2 > maxRegexNodes then .error .limit
              else
                .ok (Regex.mkSeq (atom.repeatN lo) (atom.repeatUpTo (hi - lo)), afterLazy)
        | _ => .ok (atom, rest)

  parseDigits (cs : List Char) : Option (Nat × List Char) :=
    let ds := cs.takeWhile (fun c => '0' ≤ c && c ≤ '9')
    if ds.isEmpty then none
    else
      match (String.ofList ds).toNat? with
      | some n => some (n, cs.drop ds.length)
      | none => none

  parseBraceQuant (cs : List Char) : Option (Nat × Option Nat × List Char) := do
    let (lo, r1) ← parseDigits cs
    match r1 with
    | '}' :: rest => some (lo, some lo, rest)
    | ',' :: '}' :: rest => some (lo, none, rest)
    | ',' :: rest =>
      let (hi, r2) ← parseDigits rest
      match r2 with
      | '}' :: rest3 => some (lo, some hi, rest3)
      | _ => none
    | _ => none

  parseAtom : Nat → List Char → Except ParseError (Regex × List Char)
    | 0, _ => .error .unsupported
    | fuel + 1, cs =>
      match cs with
      | [] => .error .unsupported
      | '^' :: _ | '$' :: _ | '*' :: _ | '+' :: _ | '?' :: _
      | ')' :: _ | '|' :: _ | '{' :: _ | '}' :: _ | ']' :: _ => .error .unsupported
      | '.' :: rest => .ok (.anyDot, rest)
      | '(' :: '?' :: ':' :: rest =>
        -- Non-capturing group `(?:...)`
        do
          let (inner, rem) ← parseAlt fuel rest
          match rem with
          | ')' :: after => .ok (inner, after)
          | _ => .error .unsupported
      | '(' :: '?' :: _ =>
        -- Lookaround / named groups / flags: conservatively unsupported
        .error .unsupported
      | '(' :: rest =>
        do
          let (inner, rem) ← parseAlt fuel rest
          match rem with
          | ')' :: after => .ok (inner, after)
          | _ => .error .unsupported
      | '[' :: rest => supported (parseCharClass rest)
      | '\\' :: c :: rest => supported (parseEscape c rest)
      | '\\' :: [] => .error .unsupported
      | c :: rest => .ok (.char c, rest)

  parseUnicodeProp (cs : List Char) : Option (List (Char × Char) × List Char) :=
    match cs with
    | '{' :: rest =>
      let (nameCs, after) := rest.span (· != '}')
      match after with
      | '}' :: tl =>
        let name := String.ofList nameCs
        if name == "Letter" || name == "L" ||
           name == "General_Category=Letter" || name == "General_Category=L" ||
           name == "gc=Letter" || name == "gc=L" then
          some (unicodeLetterRanges, tl)
        else none
      | _ => none
    | _ => none

  parseEscape (c : Char) (rest : List Char) : Option (Regex × List Char) :=
    match c with
    | 'd' => some (.charClass false digitRanges, rest)
    | 'D' => some (.charClass true digitRanges, rest)
    | 'w' => some (.charClass false wordRanges, rest)
    | 'W' => some (.charClass true wordRanges, rest)
    | 's' => some (.charClass false spaceRanges, rest)
    | 'S' => some (.charClass true spaceRanges, rest)
    | 'p' => do
      let (rs, tl) ← parseUnicodeProp rest
      some (.charClass false rs, tl)
    | 'P' => do
      let (rs, tl) ← parseUnicodeProp rest
      some (.charClass true rs, tl)
    | 't' => some (.char (Char.ofNat 0x09), rest)
    | 'n' => some (.char (Char.ofNat 0x0A), rest)
    | 'v' => some (.char (Char.ofNat 0x0B), rest)
    | 'f' => some (.char (Char.ofNat 0x0C), rest)
    | 'r' => some (.char (Char.ofNat 0x0D), rest)
    | 'x' | 'u' => do
      let (ch, tail) ← hexEscape c rest
      some (.char ch, tail)
    -- Only ECMA-262 SyntaxCharacter + `/` identity escapes are accepted; all
    -- other escapes (\b, \B, \0..\9, \c, unsupported \p/\P, \k,
    -- unknown letters) conservatively return `none` (`unknown`).
    | ch =>
      if isEcmaSyntaxEscape ch then some (.char ch, rest)
      else none

  parseCharClass (cs : List Char) : Option (Regex × List Char) := do
    let (neg, rest1) := match cs with | '^' :: tl => (true, tl) | _ => (false, cs)
    let (ranges, after) ← parseClassBody (rest1.length + 1) rest1 []
    some (.charClass neg ranges, after)

  parseClassAtom : List Char → Option (List (Char × Char) × Option Char × List Char)
    | [] => none
    | '\\' :: 'd' :: rest => some (digitRanges, none, rest)
    | '\\' :: 'w' :: rest => some (wordRanges, none, rest)
    | '\\' :: 's' :: rest => some (spaceRanges, none, rest)
    | '\\' :: 'p' :: rest => do
      let (rs, tl) ← parseUnicodeProp rest
      some (rs, none, tl)
    | '\\' :: 'b' :: rest =>
      let bs := Char.ofNat 0x08
      some ([(bs, bs)], some bs, rest)
    | '\\' :: 't' :: rest =>
      let ch := Char.ofNat 0x09
      some ([(ch, ch)], some ch, rest)
    | '\\' :: 'n' :: rest =>
      let ch := Char.ofNat 0x0A
      some ([(ch, ch)], some ch, rest)
    | '\\' :: 'v' :: rest =>
      let ch := Char.ofNat 0x0B
      some ([(ch, ch)], some ch, rest)
    | '\\' :: 'f' :: rest =>
      let ch := Char.ofNat 0x0C
      some ([(ch, ch)], some ch, rest)
    | '\\' :: 'r' :: rest =>
      let ch := Char.ofNat 0x0D
      some ([(ch, ch)], some ch, rest)
    | '\\' :: c :: rest =>
      if c == 'x' || c == 'u' then do
        let (ch, tail) ← hexEscape c rest
        some ([(ch, ch)], some ch, tail)
      else if isEcmaSyntaxEscape c || c == '-' then some ([(c, c)], some c, rest)
      else none
    | '\\' :: [] => none
    | c :: rest => some ([(c, c)], some c, rest)

  parseClassBody : Nat → List Char → List (Char × Char) → Option (List (Char × Char) × List Char)
    | 0, _, _ => none
    | _, [], _ => none
    | _, ']' :: rest, acc => some (acc.reverse, rest)
    | fuel + 1, cs, acc => do
      let (rs1, ch1?, r1) ← parseClassAtom cs
      match ch1?, r1 with
      | some lo, '-' :: ']' :: rest =>
        -- trailing literal '-'
        some (((('-', '-') :: (lo, lo) :: acc)).reverse, rest)
      | some lo, '-' :: rest =>
        let (_, ch2?, r2) ← parseClassAtom rest
        match ch2? with
        | some hi =>
          if lo.toNat ≤ hi.toNat then parseClassBody fuel r2 ((lo, hi) :: acc)
          else none
        | none => none
      | _, _ => parseClassBody fuel r1 (rs1.reverse ++ acc)

/-- Parse an ECMA-262 regex string into our verified `Regex` AST (with unanchored
search semantics: wraps unanchored branches in `.*` = `star anyAll`).
Returns `none` for any syntax or feature outside the verified regular subset
(backreferences, lookaround, `\b`/`\B` outside classes, mid-pattern anchors,
`\p{...}`, `\c`, unknown letter/digit escapes, large or deeply
nested quantifiers exceeding `maxRegexNodes`, etc.), so the caller reports
`unknown` instead of approximating. -/
def Regex.parseEcma? (pat : String) : Option Regex :=
  (parseEcma pat).toOption

end Leanpact
