import SchemaFits.Basic

/-!
# Executable validator

`validate` is a Boolean validator for the normalized schema model. The theorem
`validate_iff` proves it agrees with the specification `Accepts`.
-/

namespace SchemaFits

/-- Executable `LowerOk`. -/
def lowerB : Option Bound → Rat → Bool
  | none, _ => true
  | some b, q => if b.excl = true then decide (b.val < q) else decide (b.val ≤ q)

/-- Executable `UpperOk`. -/
def upperB : Option Bound → Rat → Bool
  | none, _ => true
  | some b, q => if b.excl = true then decide (q < b.val) else decide (q ≤ b.val)

/-- Executable `LenOk`. -/
def lenB (lo hi : Option Nat) (n : Nat) : Bool :=
  (match lo with
   | none => true
   | some m => decide (m ≤ n)) &&
  (match hi with
   | none => true
   | some m => decide (n ≤ m))

/-- Whether a primitive equals a value. -/
def Prim.matches : Prim → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => decide (a = b)
  | .str a, .str b => a == b
  | _, _ => false

/-- Executable `ScalarAccepts`. -/
def scalarB (s : Scalar) (v : JVal) : Bool :=
  s.types.allows v.kind &&
  (match v with
   | .num q => lowerB s.lower q && upperB s.upper q
   | .str t => lenB s.minLength s.maxLength t.length
   | .arr xs => lenB s.minItems s.maxItems xs.length
   | _ => true) &&
  (match s.enum with
   | none => true
   | some es => es.any (fun p => p.matches v))

/-- Executable `Accepts`. -/
def validate (s : Schema) (v : JVal) : Bool :=
  scalarB s.base v &&
  (match v with
   | .obj kvs =>
     s.required.all (fun k => kvs.any (fun p => p.1 == k)) &&
     kvs.all (fun p => scalarB (s.propSchema p.1) p.2)
   | _ => true)

theorem lowerB_iff (b : Option Bound) (q : Rat) : lowerB b q = true ↔ LowerOk b q := by
  cases b with
  | none => simp [lowerB, LowerOk]
  | some b => cases h : b.excl <;> simp [lowerB, LowerOk, h]

theorem upperB_iff (b : Option Bound) (q : Rat) : upperB b q = true ↔ UpperOk b q := by
  cases b with
  | none => simp [upperB, UpperOk]
  | some b => cases h : b.excl <;> simp [upperB, UpperOk, h]

theorem lenB_iff (lo hi : Option Nat) (n : Nat) : lenB lo hi n = true ↔ LenOk lo hi n := by
  cases lo <;> cases hi <;> simp [lenB, LenOk]

theorem Prim.matches_iff (p : Prim) (v : JVal) : p.matches v = true ↔ p.toJVal = v := by
  cases p <;> cases v <;> simp [Prim.matches, Prim.toJVal]

theorem enumB_iff (e : Option (List Prim)) (v : JVal) :
    (match e with
     | none => true
     | some es => es.any (fun p => p.matches v)) = true ↔
    (∀ es, e = some es → ∃ p ∈ es, p.toJVal = v) := by
  cases e with
  | none => simp
  | some es => simp [Prim.matches_iff]

theorem scalarB_iff (s : Scalar) (v : JVal) : scalarB s v = true ↔ ScalarAccepts s v := by
  unfold scalarB ScalarAccepts
  rw [Bool.and_eq_true, Bool.and_eq_true, enumB_iff]
  cases v with
  | num q => simp [lowerB_iff, upperB_iff, and_assoc]
  | str t => simp [lenB_iff, and_assoc]
  | arr xs => simp [lenB_iff, and_assoc]
  | null => simp
  | bool b => simp
  | obj kvs => simp

theorem validate_iff (s : Schema) (v : JVal) : validate s v = true ↔ Accepts s v := by
  unfold validate Accepts
  rw [Bool.and_eq_true, scalarB_iff]
  cases v with
  | obj kvs =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, scalarB_iff]
    constructor
    · rintro ⟨hb, hr, hp⟩
      refine ⟨hb, fun kvs' h => ?_⟩
      cases h
      refine ⟨fun k hk => ?_, fun k x hx => hp (k, x) hx⟩
      obtain ⟨⟨k', x⟩, hm, rfl⟩ := hr k hk
      exact ⟨x, hm⟩
    · rintro ⟨hb, h⟩
      obtain ⟨hr, hp⟩ := h kvs rfl
      refine ⟨hb, fun k hk => ?_, fun p hp' => hp p.1 p.2 hp'⟩
      obtain ⟨x, hx⟩ := hr k hk
      exact ⟨(k, x), hx, rfl⟩
  | null => simp
  | bool b => simp
  | num q => simp
  | str t => simp
  | arr xs => simp

end SchemaFits
