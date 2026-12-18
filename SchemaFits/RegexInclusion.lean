import SchemaFits.Regex

/-!
# Verified derivative inclusion beyond structural rules

Each product-state certificate checks nullable implication and closure under
one representative of every character interval. Interval endpoints come from
the literals and character classes in the current pair of residuals.
-/

namespace SchemaFits

private def charTests (n : Nat) (rs : List (Char × Char)) : Bool :=
  rs.any fun (lo, hi) => decide (lo.toNat ≤ n && n ≤ hi.toNat)

private def dotExcluded (n : Nat) : Bool :=
  [10, 13, 0x2028, 0x2029].contains n

private def derivAt (n : Nat) : Regex → Regex
  | .empty => .empty
  | .eps => .empty
  | .anyAll => .eps
  | .anyDot => if dotExcluded n then .empty else .eps
  | .char c => if n == c.toNat then .eps else .empty
  | .charClass neg rs =>
    if (if neg then !charTests n rs else charTests n rs) then .eps else .empty
  | .seq a b =>
    let d := Regex.mkSeq (derivAt n a) b
    if a.nullable then Regex.mkAlt d (derivAt n b) else d
  | .alt a b => Regex.mkAlt (derivAt n a) (derivAt n b)
  | .star a => Regex.mkSeq (derivAt n a) (.star a)

private theorem dotExcluded_eq (c : Char) : dotExcluded c.toNat = isLineTerminator c := by
  simp only [dotExcluded, List.contains_cons, List.contains_nil, Bool.or_false, isLineTerminator]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq]
  have h10 : c.toNat = 10 ↔ c = '\n' := Char.toNat_inj (d := '\n')
  have h13 : c.toNat = 13 ↔ c = '\r' := Char.toNat_inj (d := '\r')
  simp only [h10, h13]
  simp only [or_assoc]

private theorem derivAt_char (c : Char) (r : Regex) : derivAt c.toNat r = r.deriv c := by
  induction r with
  | empty | eps | anyAll => rfl
  | anyDot => simp only [derivAt, Regex.deriv, dotExcluded_eq]
  | char d =>
    have he : (c.toNat == d.toNat) = (c == d) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Char.toNat_inj]
    simp only [derivAt, Regex.deriv, he]
  | charClass n rs => rfl
  | seq a b ha hb => simp only [derivAt, Regex.deriv, ha, hb]
  | alt a b ha hb => simp only [derivAt, Regex.deriv, ha, hb]
  | star a ha => simp only [derivAt, Regex.deriv, ha]

private def classCuts (rs : List (Char × Char)) : List Nat :=
  rs.flatMap fun (lo, hi) => [lo.toNat, hi.toNat + 1]

private def literalCuts (n : Nat) : List Nat :=
  [n, n + 1]

private def dotCuts : List Nat :=
  [10, 13, 0x2028, 0x2029].flatMap literalCuts

private def regexCuts : Regex → List Nat
  | .anyDot => dotCuts
  | .char c => literalCuts c.toNat
  | .charClass _ rs => classCuts rs
  | .seq a b | .alt a b => regexCuts a ++ regexCuts b
  | .star a => regexCuts a
  | _ => []

private theorem literalClass {c k n : Nat}
    (h : ∀ t ∈ literalCuts k, (t ≤ c ↔ t ≤ n)) :
    (c = k ↔ n = k) := by
  have hm := h k (by simp [literalCuts])
  have hn := h (k + 1) (by simp [literalCuts])
  omega

private theorem classTests_eq {c n : Nat} (rs : List (Char × Char))
    (h : ∀ t ∈ classCuts rs, (t ≤ c ↔ t ≤ n)) : charTests c rs = charTests n rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨lo, hi⟩
    have hlo := h lo.toNat (by simp [classCuts])
    have hhi := h (hi.toNat + 1) (by simp [classCuts])
    have hrest := ih (fun t ht => h t (List.mem_append_right _ ht))
    have hr : (lo.toNat ≤ c ∧ c ≤ hi.toNat) ↔ (lo.toNat ≤ n ∧ n ≤ hi.toNat) := by omega
    have hd : decide (lo.toNat ≤ c ∧ c ≤ hi.toNat) =
        decide (lo.toNat ≤ n ∧ n ≤ hi.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hr
    change (decide (lo.toNat ≤ c ∧ c ≤ hi.toNat) || charTests c rs) =
      (decide (lo.toNat ≤ n ∧ n ≤ hi.toNat) || charTests n rs)
    rw [hd, hrest]

private theorem dotExcluded_congr {c n : Nat}
    (h : ∀ t ∈ dotCuts, (t ≤ c ↔ t ≤ n)) : dotExcluded c = dotExcluded n := by
  apply Bool.eq_iff_iff.mpr
  simp only [dotExcluded, List.contains_iff_mem]
  constructor
  · intro hc
    exact (literalClass (fun t ht =>
      h t (List.mem_flatMap.mpr ⟨c, hc, ht⟩))).mp rfl ▸ hc
  · intro hn
    exact (literalClass (fun t ht =>
      h t (List.mem_flatMap.mpr ⟨n, hn, ht⟩))).mpr rfl ▸ hn

private theorem derivAt_congr (r : Regex) {c n : Nat}
    (h : ∀ t ∈ regexCuts r, (t ≤ c ↔ t ≤ n)) : derivAt c r = derivAt n r := by
  induction r with
  | empty | eps | anyAll => rfl
  | anyDot => simp only [derivAt, dotExcluded_congr h]
  | char x =>
    have he : (c == x.toNat) = (n == x.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [beq_iff_eq] using literalClass h
    simp only [derivAt, he]
  | charClass neg rs => simp only [derivAt, classTests_eq rs h]
  | seq a b ha hb | alt a b ha hb =>
    have hA := ha (fun t ht => h t (List.mem_append_left _ ht))
    have hB := hb (fun t ht => h t (List.mem_append_right _ ht))
    simp only [derivAt, hA, hB]
  | star a ha => simp only [derivAt, ha h]

private def representative (c : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => if t ≤ c then max t (representative c ts) else representative c ts

private theorem representative_le (c : Nat) (ts : List Nat) : representative c ts ≤ c := by
  induction ts with
  | nil => exact Nat.zero_le c
  | cons t ts ih =>
    simp only [representative]
    split <;> omega

private theorem representative_mem (c : Nat) (ts : List Nat) : representative c ts ∈ 0 :: ts := by
  induction ts with
  | nil => simp [representative]
  | cons t ts ih =>
    simp only [representative]
    split
    · by_cases hh : t ≤ representative c ts
      · rw [Nat.max_eq_right hh]
        rw [List.mem_cons] at ih ⊢
        exact ih.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
      · rw [Nat.max_eq_left (by omega)]
        simp
    · rw [List.mem_cons] at ih ⊢
      exact ih.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))

private theorem representative_class {c t : Nat} {ts : List Nat} (ht : t ∈ ts) :
    t ≤ c ↔ t ≤ representative c ts := by
  constructor
  · intro hc
    induction ts with
    | nil => cases ht
    | cons u us ih =>
      rcases List.mem_cons.mp ht with rfl | htail
      · simp only [representative, hc, ite_true]
        omega
      · have ht' := ih htail
        simp only [representative]
        split <;> omega
  · intro hr
    exact Nat.le_trans hr (representative_le c ts)

private abbrev State := Regex × Regex

private def cuts (s : State) : List Nat :=
  regexCuts s.1 ++ regexCuts s.2

private def alphabet (s : State) : List Nat :=
  (0 :: cuts s).eraseDups

private def next (s : State) (n : Nat) : State :=
  (derivAt n s.1, derivAt n s.2)

private theorem successor_covered (s : State) (c : Char) :
    ∃ n ∈ alphabet s, next s n = (s.1.deriv c, s.2.deriv c) := by
  let n := representative c.toNat (cuts s)
  refine ⟨n, List.mem_eraseDups.mpr (representative_mem _ _), ?_⟩
  have hl := derivAt_congr s.1 (c := c.toNat) (n := n)
    (fun t ht => representative_class (List.mem_append_left _ ht))
  have hr := derivAt_congr s.2 (c := c.toNat) (n := n)
    (fun t ht => representative_class (List.mem_append_right _ ht))
  simp only [next, ← hl, ← hr, derivAt_char]

private def nullableImplies (s : State) : Bool :=
  !s.1.nullable || s.2.nullable

private def closed (seen : List State) : Bool :=
  seen.all fun s =>
    nullableImplies s && (alphabet s).all fun c =>
      let t := next s c
      t.1 == t.2 || seen.contains t

private theorem closed_sound {seen : List State} (h : closed seen = true) (cs : List Char)
    {s : State} (hs : s ∈ seen) (ha : s.1.Matches cs) : s.2.Matches cs := by
  induction cs generalizing s with
  | nil =>
    have hh := List.all_eq_true.mp h s hs
    simp only [Bool.and_eq_true] at hh
    have hn := (Regex.nullable_iff s.1).mpr ha
    have hb := hh.1
    simp [nullableImplies, hn] at hb
    exact (Regex.nullable_iff s.2).mp hb
  | cons c cs ih =>
    have hh := List.all_eq_true.mp h s hs
    simp only [Bool.and_eq_true] at hh
    obtain ⟨n, hn, hd⟩ := successor_covered s c
    have hb := List.all_eq_true.mp hh.2 n hn
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    have hda := (Regex.deriv_iff s.1 c cs).mpr ha
    apply (Regex.deriv_iff s.2 c cs).mp
    rw [← show (next s n).2 = s.2.deriv c from congrArg Prod.snd hd]
    rw [← show (next s n).1 = s.1.deriv c from congrArg Prod.fst hd] at hda
    rcases hb with he | hm
    · exact he ▸ hda
    · exact ih hm hda

private def nodeLimit : Regex → Nat
  | .seq a b | .alt a b => 1 + nodeLimit a + nodeLimit b
  | .star a => 1 + nodeLimit a
  | .charClass _ rs => 1 + rs.length
  | _ => 1

private def explore : Nat → List State → List State → Option (List State)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, s :: todo, seen =>
    if seen.contains s || s.1 == s.2 then explore fuel todo seen
    else if !nullableImplies s || nodeLimit s.1 + nodeLimit s.2 > 768 then none
    else
      let reps := alphabet s
      if reps.length > 128 then none
      else
        let ns := (reps.map (next s)).eraseDups.filter fun p => p.1 != p.2
        explore fuel (ns ++ todo) (s :: seen)

/-- Prove regex inclusion by checking a bounded derivative-product certificate.
Exhaustion or an inconclusive search returns false, never compatibility. -/
def Regex.derivativeSubsumes (a b : Regex) : Bool :=
  match explore 192 [(a, b)] [] with
  | some seen => seen.contains (a, b) && closed seen
  | none => false

theorem Regex.derivativeSubsumes_sound {a b : Regex} (h : a.derivativeSubsumes b = true) :
    ∀ cs, a.Matches cs → b.Matches cs := by
  unfold Regex.derivativeSubsumes at h
  split at h
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact fun cs hm => closed_sound h.2 cs h.1 hm
  · contradiction

end SchemaFits
