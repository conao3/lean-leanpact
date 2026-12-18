import SchemaFits.Validate

/-!
# Subsumption

`subsumes old new` is a sufficient (not necessary) syntactic condition for
`Compatible old new`. `subsumes_sound` proves it.
-/

namespace SchemaFits

/-- `old`'s lower bound implies `new`'s lower bound. -/
def lowerSub : Option Bound → Option Bound → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => decide (y.val < x.val) || (decide (y.val = x.val) && (x.excl || !y.excl))

/-- `old`'s upper bound implies `new`'s upper bound. -/
def upperSub : Option Bound → Option Bound → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => decide (x.val < y.val) || (decide (y.val = x.val) && (x.excl || !y.excl))

/-- `old`'s minimum length implies `new`'s minimum length. -/
def lenLoSub (a b : Option Nat) : Bool :=
  match b with
  | none => true
  | some m => decide (m ≤ a.getD 0)

/-- `old`'s maximum length implies `new`'s maximum length. -/
def lenHiSub (a b : Option Nat) : Bool :=
  match b, a with
  | none, _ => true
  | some _, none => false
  | some m, some n => decide (n ≤ m)

/-- Every kind of `a` is a kind of `b`. -/
def kindsSub (a b : Kinds) : Bool :=
  (!a.null || b.null) && (!a.bool || b.bool) && (!a.int || b.int) && (!a.frac || b.frac) &&
  (!a.str || b.str) && (!a.arr || b.arr) && (!a.obj || b.obj)

/-- Sufficient condition for `ScalarAccepts a v → ScalarAccepts b v`. -/
def scalarSub (a b : Scalar) : Bool :=
  (match a.enum with
   | some es => es.all (fun p => !scalarB a p.toJVal || scalarB b p.toJVal)
   | none => false) ||
  (b.enum.isNone && kindsSub a.types b.types &&
   (!(a.types.int || a.types.frac) || (lowerSub a.lower b.lower && upperSub a.upper b.upper)) &&
   (!a.types.str || (lenLoSub a.minLength b.minLength && lenHiSub a.maxLength b.maxLength)) &&
   (!a.types.arr || (lenLoSub a.minItems b.minItems && lenHiSub a.maxItems b.maxItems)))

/-- Sufficient condition for the object part of `Compatible`. -/
def objSub (a b : Schema) : Bool :=
  b.required.all (fun k => a.required.contains k) &&
  a.props.all (fun p => scalarSub p.2 (b.propSchema p.1)) &&
  b.props.all (fun p => (a.props.lookup p.1).isSome || scalarSub a.additional p.2) &&
  scalarSub a.additional b.additional

/-- Sufficient condition for `Compatible a b`. -/
def subsumes (a b : Schema) : Bool :=
  scalarSub a.base b.base && (!a.base.types.obj || objSub a b)

theorem lowerSub_sound {x y : Option Bound} {q : Rat} (h : lowerSub x y = true)
    (hx : LowerOk x q) : LowerOk y q := by
  match x, y with
  | _, none => trivial
  | none, some _ => simp [lowerSub] at h
  | some x, some y =>
    simp only [lowerSub, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    simp only [LowerOk] at hx ⊢
    cases hxe : x.excl <;> cases hye : y.excl <;> simp [hxe, hye] at hx h ⊢ <;> grind

theorem upperSub_sound {x y : Option Bound} {q : Rat} (h : upperSub x y = true)
    (hx : UpperOk x q) : UpperOk y q := by
  match x, y with
  | _, none => trivial
  | none, some _ => simp [upperSub] at h
  | some x, some y =>
    simp only [upperSub, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    simp only [UpperOk] at hx ⊢
    cases hxe : x.excl <;> cases hye : y.excl <;> simp [hxe, hye] at hx h ⊢ <;> grind

theorem lenSub_sound {a a' b b' : Option Nat} {n : Nat} (hlo : lenLoSub a b = true)
    (hhi : lenHiSub a' b' = true) (h : LenOk a a' n) : LenOk b b' n := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro m hm
    subst hm
    cases a with
    | none => simp [lenLoSub] at hlo; omega
    | some k => simp [lenLoSub] at hlo; have := h1 k rfl; omega
  · intro m hm
    subst hm
    cases a' with
    | none => simp [lenHiSub] at hhi
    | some k => simp [lenHiSub] at hhi; have := h2 k rfl; omega

theorem kindsSub_sound {a b : Kinds} {k : Kind} (h : kindsSub a b = true)
    (ha : a.allows k = true) : b.allows k = true := by
  simp only [kindsSub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  cases k <;> simp only [Kinds.allows] at ha ⊢ <;> grind

theorem num_kind_allows {t : Kinds} {q : Rat} (h : t.allows (JVal.num q).kind = true) :
    (t.int || t.frac) = true := by
  simp only [JVal.kind] at h
  split at h <;> simp_all [Kinds.allows]

theorem scalarSub_sound {a b : Scalar} {v : JVal} (h : scalarSub a b = true)
    (hv : ScalarAccepts a v) : ScalarAccepts b v := by
  unfold scalarSub at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · cases he : a.enum with
    | none => simp [he] at h
    | some es =>
      rw [he, List.all_eq_true] at h
      obtain ⟨p, hp, rfl⟩ := hv.2.2.2.2 es he
      have := h p hp
      rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, scalarB_iff,
        scalarB_iff] at this
      rcases this with h' | h'
      · exact absurd hv h'
      · exact h'
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨hen, hk⟩, hnum⟩, hstr⟩, harr⟩ := h
    obtain ⟨ht, hn, hs, ha, _⟩ := hv
    refine ⟨kindsSub_sound hk ht, ?_, ?_, ?_, ?_⟩
    · rintro q rfl
      have hk' := num_kind_allows ht
      rcases hnum with hnum | ⟨hl, hu⟩
      · simp_all
      · exact ⟨lowerSub_sound hl (hn q rfl).1, upperSub_sound hu (hn q rfl).2⟩
    · rintro t rfl
      rcases hstr with hstr | ⟨hl, hu⟩
      · simp_all [JVal.kind, Kinds.allows]
      · exact lenSub_sound hl hu (hs t rfl)
    · rintro xs rfl
      rcases harr with harr | ⟨hl, hu⟩
      · simp_all [JVal.kind, Kinds.allows]
      · exact lenSub_sound hl hu (ha xs rfl)
    · intro es hes
      simp [hen] at hes

theorem lookup_mem {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p t ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have hk' : (k == k') = false := by simp [hk]
      simp only [List.lookup, hk'] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem objSub_prop {a b : Schema} (h : objSub a b = true) (k : String) {x : JVal}
    (hx : ScalarAccepts (a.propSchema k) x) : ScalarAccepts (b.propSchema k) x := by
  simp only [objSub, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨_, hap⟩, hbp⟩, hadd⟩ := h
  cases ha : a.props.lookup k with
  | some sa =>
    have hs : a.propSchema k = sa := by simp [Schema.propSchema, ha]
    rw [hs] at hx
    exact scalarSub_sound (hap (k, sa) (lookup_mem ha)) hx
  | none =>
    have hs : a.propSchema k = a.additional := by simp [Schema.propSchema, ha]
    rw [hs] at hx
    cases hb : b.props.lookup k with
    | some sb =>
      have hs' : b.propSchema k = sb := by simp [Schema.propSchema, hb]
      rw [hs']
      rcases hbp (k, sb) (lookup_mem hb) with h' | h'
      · simp [ha] at h'
      · exact scalarSub_sound h' hx
    | none =>
      have hs' : b.propSchema k = b.additional := by simp [Schema.propSchema, hb]
      rw [hs']
      exact scalarSub_sound hadd hx

theorem objSub_required {a b : Schema} (h : objSub a b = true) {k : String}
    (hk : k ∈ b.required) : k ∈ a.required := by
  simp only [objSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact h.1.1.1 k hk

/-- Soundness of the subsumption test. -/
theorem subsumes_sound {a b : Schema} (h : subsumes a b = true) : Compatible a b := by
  intro v ⟨hbase, hobj⟩
  simp only [subsumes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hsc, ho⟩ := h
  refine ⟨scalarSub_sound hsc hbase, ?_⟩
  rintro kvs rfl
  rcases ho with ho | ho
  · have := hbase.1
    simp [JVal.kind, Kinds.allows, ho] at this
  · obtain ⟨hreq, hprop⟩ := hobj kvs rfl
    exact ⟨fun k hk => hreq k (objSub_required ho hk),
      fun k x hx => objSub_prop ho k (hprop k x hx)⟩

end SchemaFits
