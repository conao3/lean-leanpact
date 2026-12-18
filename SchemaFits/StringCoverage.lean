import SchemaFits.Validate
import Std.Data.HashSet.Lemmas

/-!
# Exact coverage of a string length interval by a finite enumeration

A finite set may contain every Unicode string of a given positive length.
The executable test first rules out unbounded lengths and lengths beyond
the binary alphabet capacity of the enumeration. Only the remaining finite language needs checking.
-/

namespace SchemaFits

private def allCodes : Nat → (Char → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p (Char.ofNat n) && allCodes n p

private theorem allCodes_iff (n : Nat) (p : Char → Bool) :
    allCodes n p = true ↔ ∀ i < n, p (Char.ofNat i) = true := by
  induction n with
  | zero => simp [allCodes]
  | succ n ih =>
    rw [allCodes, Bool.and_eq_true, ih]
    exact ⟨fun ⟨last, rest⟩ i hi => if h : i = n then h ▸ last else rest i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

private theorem allChars_iff (p : Char → Bool) :
    allCodes 0x110000 p = true ↔ ∀ c, p c = true := by
  rw [allCodes_iff]
  constructor
  · intro h c
    have valid := c.valid
    have bound : c.toNat < 0x110000 := by
      unfold UInt32.isValidChar Nat.isValidChar at valid
      unfold Char.toNat
      omega
    simpa using h c.toNat bound
  · exact fun h i _ => h (Char.ofNat i)

private def allWords : Nat → (List Char → Bool) → Bool
  | 0, p => p []
  | n + 1, p => allCodes 0x110000 fun c => allWords n fun cs => p (c :: cs)

private theorem allWords_iff (n : Nat) (p : List Char → Bool) :
    allWords n p = true ↔ ∀ cs, cs.length = n → p cs = true := by
  induction n generalizing p with
  | zero => simp [allWords]
  | succ n ih =>
    rw [allWords, allChars_iff]
    constructor
    · intro h cs he
      cases cs with
      | nil => simp at he
      | cons c cs => exact (ih _).mp (h c) cs (by simpa using he)
    · intro h c
      exact (ih _).mpr fun cs he => h (c :: cs) (by simp [he])

private def allLengths : Nat → (Nat → Bool) → Bool
  | 0, p => p 0
  | n + 1, p => p (n+1) && allLengths n p

private theorem allLengths_iff (n : Nat) (p : Nat → Bool) :
    allLengths n p = true ↔ ∀ i ≤ n, p i = true := by
  induction n with
  | zero => simp [allLengths]
  | succ n ih =>
    rw [allLengths, Bool.and_eq_true, ih]
    exact ⟨fun ⟨last, rest⟩ i hi => if h : i = n+1 then h ▸ last else rest i (by omega),
      fun h => ⟨h _ (by omega), fun i hi => h i (by omega)⟩⟩

private def strings (es : List Prim) : List String :=
  es.filterMap fun | .str s => some s | _ => none

private theorem strings_mem {es : List Prim} {s : String} :
    s ∈ strings es ↔ ∃ p ∈ es, p.toJVal = .str s := by
  simp only [strings, List.mem_filterMap]
  apply exists_congr
  intro p
  cases p <;> simp [Prim.toJVal]

private theorem filter_split (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-- A binary subalphabet already requires exponentially many distinct words.
This bound keeps the word search at logarithmic stack depth even for a huge
maxLength. The decision procedure never needs to compute a large power. -/
private theorem binary_count (n : Nat) (words : List (List Char))
    (all : ∀ cs : List Char, cs.length = n → cs ∈ words) :
    2 ^ n ≤ words.length := by
  induction n generalizing words with
  | zero => exact List.length_pos_of_mem (all [] rfl)
  | succ n ih =>
    let p := fun xs : List Char => xs.head? == some 'a'
    have sufficesFor (f : List Char → Bool) (c : Char)
        (hc : ∀ cs, f (c :: cs) = true) : 2 ^ n ≤ (words.filter f).length := by
      have aux := ih ((words.filter f).map List.tail) (by
        intro cs hl
        exact List.mem_map.mpr ⟨c :: cs,
          List.mem_filter.mpr ⟨all _ (by simp [hl]), hc cs⟩, rfl⟩)
      simpa using aux
    have left := sufficesFor p 'a' (fun _ => rfl)
    have right := sufficesFor (fun xs => !p xs) 'b' (fun _ => rfl)
    have size := filter_split words p
    rw [Nat.pow_succ]
    omega

/-- Check whether every string allowed by the source lengths belongs to
the target enumeration. A missing target enumeration imposes no restriction.
Only called for a nonempty source length interval. -/
def stringEnumSub (a b : Scalar) : Bool :=
  match b.enum with
  | none => true
  | some es =>
    match a.maxLength with
    | none => false
    | some hi =>
      let xs := strings es
      if hi > xs.length.log2 then false else
      let accepted := Std.HashSet.ofList xs
      allLengths hi fun n =>
          !lenB a.minLength a.maxLength n ||
          allWords n fun cs => accepted.contains (String.ofList cs)

private theorem member_iff (es : List Prim) (s : String) :
    (Std.HashSet.ofList (strings es)).contains s = true ↔ ∃ p ∈ es, p.toJVal = .str s := by
  rw [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList, List.contains_iff_mem, strings_mem]

theorem stringEnumSub_iff {a b : Scalar} (nonempty : ∃ n, LenOk a.minLength a.maxLength n) :
    stringEnumSub a b = true ↔
      ∀ s : String, LenOk a.minLength a.maxLength s.length →
        ∀ es, b.enum = some es → ∃ p ∈ es, p.toJVal = .str s := by
  unfold stringEnumSub
  cases hb : b.enum with
  | none => simp
  | some es =>
    simp only [Option.some.injEq, forall_eq']
    have bound (h : ∀ s : String, LenOk a.minLength a.maxLength s.length →
        ∃ p ∈ es, p.toJVal = .str s) (n : Nat) (hn : LenOk a.minLength a.maxLength n) :
        n ≤ (strings es).length.log2 := by
      have hwords := binary_count n ((strings es).map String.toList) (by
        intro cs hc
        exact List.mem_map.mpr ⟨String.ofList cs,
          strings_mem.mpr (h _ (by simpa [hc] using hn)), String.toList_ofList⟩)
      rw [List.length_map] at hwords
      have pos : 0 < 2 ^ n := by exact Nat.pow_pos (by decide)
      exact (Nat.le_log2 (by omega)).mpr hwords
    obtain ⟨k, hk⟩ := nonempty
    cases ha : a.maxLength with
    | none =>
      rw [ha] at bound
      simp only [Bool.false_eq_true, false_iff]
      intro h
      let n := (strings es).length.log2 + k + 1
      have hn := bound h n ⟨fun l hl => Nat.le_trans (hk.1 l hl) (by unfold n; omega), by simp⟩
      unfold n at hn
      omega
    | some hi =>
      have hiOk : LenOk a.minLength a.maxLength hi := by
        refine ⟨fun l hl => Nat.le_trans (hk.1 l hl) (hk.2 hi ha), ?_⟩
        intro m hm
        rw [ha] at hm
        cases hm
        exact Nat.le_refl _
      rw [ha] at bound hiOk
      simp only
      split
      · rename_i ht
        exact ⟨by simp, fun h => False.elim (Nat.not_le_of_lt ht (bound h hi hiOk))⟩
      rw [allLengths_iff]
      constructor
      · intro hh s hs
        have test := hh s.length (hs.2 _ rfl)
        have yes := (lenB_iff ..).mpr hs
        simp only [yes, Bool.not_true, Bool.false_or, allWords_iff] at test
        simpa only [String.ofList_toList, member_iff] using test s.toList String.length_toList
      · intro h n _
        by_cases ok : lenB a.minLength (some hi) n = true
        · rw [Bool.or_eq_true]
          right
          rw [allWords_iff]
          intro cs hc
          apply (member_iff ..).mpr
          apply h
          rw [String.length_ofList, hc]
          exact (lenB_iff ..).mp ok
        · simp [ok]

end SchemaFits
