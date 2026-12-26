import Leanpact.ScalarSubsume

/-!
# Exact structural equality for subsumption

This is equality of the actual modeled schemas, not of printed text or a
normalization that could lose an evaluation annotation. List order and
multiplicity are preserved, including inside `oneOf`.
-/

namespace Leanpact

deriving instance DecidableEq for Scalar

private def sameList (cmp : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => cmp x y && sameList cmp xs ys
  | _, _ => false

private def sameOption (cmp : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => cmp x y
  | _, _ => false

private def samePair (left : α → α → Bool) (right : β → β → Bool)
    (x y : α × β) : Bool :=
  left x.1 y.1 && right x.2 y.2

private def sameDec [DecidableEq α] (x y : α) : Bool :=
  decide (x = y)

private theorem sameDec_sound [DecidableEq α] {x y : α} (h : sameDec x y = true) : x = y :=
  of_decide_eq_true h

private theorem sameList_sound {cmp : α → α → Bool}
    (hc : ∀ {x y}, cmp x y = true → x = y) {xs ys : List α}
    (h : sameList cmp xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sameList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [sameList] at h
    | cons y ys =>
      simp only [sameList, Bool.and_eq_true] at h
      rw [hc h.1, ih h.2]

private theorem sameOption_sound {cmp : α → α → Bool}
    (hc : ∀ {x y}, cmp x y = true → x = y) {x y : Option α}
    (h : sameOption cmp x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [sameOption]
  exact hc h

private theorem samePair_sound {l : α → α → Bool} {r : β → β → Bool}
    (hl : ∀ {x y}, l x y = true → x = y) (hr : ∀ {x y}, r x y = true → x = y)
    {x y : α × β} (h : samePair l r x y = true) : x = y := by
  simp only [samePair, Bool.and_eq_true] at h
  exact Prod.ext (hl h.1) (hr h.2)

private def jvalSameF : Nat → JVal → JVal → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => sameDec a b
  | _ + 1, .num a, .num b => sameDec a b
  | _ + 1, .str a, .str b => sameDec a b
  | n + 1, .arr a, .arr b => sameList (jvalSameF n) a b
  | n + 1, .obj a, .obj b => sameList (samePair sameDec (jvalSameF n)) a b
  | _ + 1, _, _ => false

private theorem jvalSameF_sound {n : Nat} {a b : JVal} (h : jvalSameF n a b = true) : a = b := by
  induction n generalizing a b with
  | zero => simp [jvalSameF] at h
  | succ n ih =>
    cases a <;> cases b <;> simp only [jvalSameF] at h <;> try contradiction
    · rfl
    · rw [sameDec_sound h]
    · rw [sameDec_sound h]
    · rw [sameDec_sound h]
    · rw [sameList_sound (fun h' => ih h') h]
    · rw [sameList_sound (samePair_sound sameDec_sound (fun h' => ih h')) h]

private theorem andTrue {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := by
  simpa only [Bool.and_eq_true] using h

private theorem sameDec_refl [DecidableEq α] (x : α) : sameDec x x = true := by
  simp [sameDec]

private theorem sameList_refl {cmp : α → α → Bool} {xs : List α}
    (hc : ∀ x ∈ xs, cmp x x = true) : sameList cmp xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sameList, Bool.and_eq_true]
    exact ⟨hc x (List.mem_cons_self ..), ih (fun y h => hc y (List.mem_cons_of_mem _ h))⟩

private theorem sameOption_refl {cmp : α → α → Bool} {o : Option α}
    (hc : ∀ x ∈ o, cmp x x = true) : sameOption cmp o o = true := by
  cases o with
  | none => rfl
  | some a => exact hc a (by simp)

private theorem jval_depthList_le {x : JVal} {xs : List JVal} (h : x ∈ xs) :
    x.depth ≤ JVal.depthList xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [JVal.depthList]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht
      omega

private theorem jval_depthMembers_le {x : String × JVal} {xs : List (String × JVal)}
    (h : x ∈ xs) : x.2.depth ≤ JVal.depthMembers xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases y with ⟨_, y⟩
    simp only [JVal.depthMembers]
    rcases List.mem_cons.mp h with rfl | ht
    · dsimp; omega
    · have := ih ht
      omega

private theorem jvalSameF_refl {n : Nat} (a : JVal) (h : a.depth < n) :
    jvalSameF n a a = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | null => rfl
    | bool _ | num _ | str _ => exact sameDec_refl _
    | arr xs =>
      apply sameList_refl
      intro x hx
      have hle := jval_depthList_le hx
      cases xs with
      | nil => cases hx
      | cons y ys =>
        simp only [JVal.depth] at h
        exact ih x (by omega)
    | obj xs =>
      apply sameList_refl
      intro x hx
      have hle := jval_depthMembers_le hx
      cases xs with
      | nil => cases hx
      | cons y ys =>
        simp only [JVal.depth] at h
        exact andTrue ⟨sameDec_refl _, ih x.2 (by omega)⟩

private def schemaSameF : Nat → Schema → Schema → Bool
  | 0, _, _ => false
  | n + 1,
    .atom a m e p i u c pr r ad lo hi pn dr ds,
    .atom b m' e' p' i' u' c' pr' r' ad' lo' hi' pn' dr' ds' =>
    let sub := schemaSameF n
    sameDec a b && sameDec m m' &&
    sameOption (sameList (fun x y => jvalSameF (x.depth + 1) x y)) e e' &&
    sameList sub p p' && sameOption sub i i' && sameDec u u' &&
    sameOption (samePair sub sameDec) c c' && sameList (samePair sameDec sub) pr pr' &&
    sameDec r r' && sameOption sub ad ad' && sameDec lo lo' && sameDec hi hi' &&
    sameOption sub pn pn' && sameDec dr dr' && sameList (samePair sameDec sub) ds ds'
  | n + 1, .allOf a, .allOf b | n + 1, .anyOf a, .anyOf b | n + 1, .oneOf a, .oneOf b =>
    sameList (schemaSameF n) a b
  | n + 1, .not a, .not b => schemaSameF n a b
  | n + 1, .cond a t e, .cond b t' e' =>
    schemaSameF n a b && sameOption (schemaSameF n) t t' && sameOption (schemaSameF n) e e'
  | _ + 1, .pattern a, .pattern b => sameDec a b
  | n + 1, .patProps p k a, .patProps p' k' b =>
    sameList (samePair sameDec (schemaSameF n)) p p' && sameDec k k' &&
      sameOption (schemaSameF n) a b
  | n + 1, .unevalProps a u, .unevalProps b v | n + 1, .unevalItems a u, .unevalItems b v =>
    schemaSameF n a b && schemaSameF n u v
  | _ + 1, _, _ => false

private theorem schemaSameF_sound {n : Nat} {a b : Schema} (h : schemaSameF n a b = true) :
    a = b := by
  induction n generalizing a b with
  | zero => simp [schemaSameF] at h
  | succ n ih =>
    cases a <;> cases b <;>
      simp only [schemaSameF, Bool.and_eq_true] at h <;> try contradiction
    · rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hm⟩, he⟩, hp⟩, hi⟩, hu⟩, hc⟩, hpr⟩, hr⟩, had⟩, hlo⟩, hhi⟩, hpn⟩, hdr⟩, hds⟩
      rw [sameDec_sound ha, sameDec_sound hm,
        sameOption_sound (sameList_sound (fun h' => jvalSameF_sound h')) he,
        sameList_sound (fun h' => ih h') hp, sameOption_sound (fun h' => ih h') hi,
        sameDec_sound hu, sameOption_sound (samePair_sound (fun h' => ih h') sameDec_sound) hc,
        sameList_sound (samePair_sound sameDec_sound (fun h' => ih h')) hpr,
        sameDec_sound hr, sameOption_sound (fun h' => ih h') had,
        sameDec_sound hlo, sameDec_sound hhi, sameOption_sound (fun h' => ih h') hpn,
        sameDec_sound hdr, sameList_sound (samePair_sound sameDec_sound (fun h' => ih h')) hds]
    · rw [sameList_sound (fun h' => ih h') h]
    · rw [sameList_sound (fun h' => ih h') h]
    · rw [sameList_sound (fun h' => ih h') h]
    · rw [ih h]
    · rw [ih h.1.1, sameOption_sound (fun h' => ih h') h.1.2,
        sameOption_sound (fun h' => ih h') h.2]
    · rw [sameDec_sound h]
    · rw [sameList_sound (samePair_sound sameDec_sound (fun h' => ih h')) h.1.1,
        sameDec_sound h.1.2, sameOption_sound (fun h' => ih h') h.2]
    · rw [ih h.1, ih h.2]
    · rw [ih h.1, ih h.2]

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
  | .unevalProps inner u => 1 + inner.nodeCount + u.nodeCount
  | .unevalItems inner u => 1 + inner.nodeCount + u.nodeCount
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

private theorem nodeCount_le_list {x : Schema} {xs : List Schema} (h : x ∈ xs) :
    x.nodeCount ≤ Schema.nodeCount.listCount xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [Schema.nodeCount.listCount]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht
      omega

private theorem nodeCount_le_pair {x : String × Schema} {xs : List (String × Schema)}
    (h : x ∈ xs) : x.2.nodeCount ≤ Schema.nodeCount.pairCount xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases y with ⟨_, y⟩
    simp only [Schema.nodeCount.pairCount]
    rcases List.mem_cons.mp h with rfl | ht
    · dsimp; omega
    · have := ih ht
      omega

private theorem nodeCount_le_patPair {x : Regex × Schema} {xs : List (Regex × Schema)}
    (h : x ∈ xs) : x.2.nodeCount ≤ Schema.nodeCount.patPairCount xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases y with ⟨_, y⟩
    simp only [Schema.nodeCount.patPairCount]
    rcases List.mem_cons.mp h with rfl | ht
    · dsimp; omega
    · have := ih ht
      omega

private theorem nodeCount_le_option {x : Schema} {o : Option Schema} (h : x ∈ o) :
    x.nodeCount ≤ Schema.nodeCount.optCount o := by
  cases o with
  | none => simp at h
  | some s =>
    obtain rfl : s = x := by simpa using h
    simp [Schema.nodeCount.optCount]

private theorem schemaSameF_refl {n : Nat} (a : Schema) (h : a.nodeCount < n) :
    schemaSameF n a a = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | atom a m e p i u c pr r ad lo hi pn dr ds =>
      simp only [schemaSameF, Bool.and_eq_true, sameDec_refl, true_and, and_true]
      unfold Schema.nodeCount at h
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact sameOption_refl (fun _ _ => sameList_refl (fun v _ => jvalSameF_refl v (by omega)))
      · exact sameList_refl (fun x hx => ih x (by have := nodeCount_le_list hx; omega))
      · exact sameOption_refl (fun x hx => ih x (by have := nodeCount_le_option hx; omega))
      · cases c with
        | none => rfl
        | some c =>
          rcases c with ⟨s, cl, ch⟩
          simp only at h
          exact andTrue ⟨ih s (by omega), sameDec_refl _⟩
      · exact sameList_refl (fun x hx =>
          andTrue ⟨sameDec_refl _, ih x.2 (by have := nodeCount_le_pair hx; omega)⟩)
      · exact sameOption_refl (fun x hx => ih x (by have := nodeCount_le_option hx; omega))
      · exact sameOption_refl (fun x hx => ih x (by have := nodeCount_le_option hx; omega))
      · exact sameList_refl (fun x hx =>
          andTrue ⟨sameDec_refl _, ih x.2 (by have := nodeCount_le_pair hx; omega)⟩)
    | allOf xs | anyOf xs | oneOf xs =>
      simp only [Schema.nodeCount] at h
      exact sameList_refl (fun x hx => ih x (by have := nodeCount_le_list hx; omega))
    | not s =>
      simp only [Schema.nodeCount] at h
      exact ih s (by omega)
    | cond s t e =>
      simp only [Schema.nodeCount] at h
      exact andTrue ⟨andTrue ⟨ih s (by omega),
        sameOption_refl (fun x hx => ih x (by have := nodeCount_le_option hx; omega))⟩,
        sameOption_refl (fun x hx => ih x (by have := nodeCount_le_option hx; omega))⟩
    | pattern r => exact sameDec_refl r
    | patProps p k a =>
      simp only [Schema.nodeCount] at h
      exact andTrue ⟨andTrue ⟨sameList_refl (fun x hx =>
        andTrue ⟨sameDec_refl _, ih x.2 (by have := nodeCount_le_patPair hx; omega)⟩),
        sameDec_refl _⟩, sameOption_refl (fun x hx => ih x (by have := nodeCount_le_option hx; omega))⟩
    | unevalProps s u | unevalItems s u =>
      simp only [Schema.nodeCount] at h
      exact andTrue ⟨ih s (by omega), ih u (by omega)⟩

/-- Check exact equality of two schemas, preserving order and annotations. -/
def Schema.structuralEq (a b : Schema) : Bool :=
  schemaSameF (a.nodeCount + 1) a b

/-- Every modeled schema compares equal to itself. -/
theorem structuralEq_refl (a : Schema) : a.structuralEq a = true :=
  schemaSameF_refl a (by omega)

/-- Exact equality preserves evaluation annotations as well as acceptance. -/
theorem structuralEq_eq {a b : Schema} (h : a.structuralEq b = true) : a = b :=
  schemaSameF_sound h

/-- Exact equality suffices for compatibility without normalizing either schema. -/
theorem structuralEq_sound {a b : Schema} (h : a.structuralEq b = true) : Compatible a b := by
  rw [show a = b from schemaSameF_sound h]
  exact fun _ hv => hv

end Leanpact
