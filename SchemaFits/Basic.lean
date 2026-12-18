/-!
# Core model

This file defines the JSON value model, the normalized schema model, and the
acceptance predicate `Accepts`. `Accepts` is a plain logical specification: it
is written independently of the validator (`validate`) and of the
compatibility check (`check`), and the main theorems relate both of them back
to it.
-/

namespace SchemaFits

/-- A JSON value. Numbers are exact rationals (JSON decimals are finite
decimals, so they are represented without loss). Objects are association lists;
the CLI parser produces objects whose keys are unique. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (q : Rat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))
  deriving Inhabited, Repr

/-- A primitive JSON value, used by `enum` and `const`. -/
inductive Prim where
  | null
  | bool (b : Bool)
  | num (q : Rat)
  | str (s : String)
  deriving DecidableEq, Repr

/-- The JSON value a primitive stands for. -/
def Prim.toJVal : Prim → JVal
  | .null => .null
  | .bool b => .bool b
  | .num q => .num q
  | .str s => .str s

/-- Whether a list of keys has no duplicates. -/
def noDupKeys : List String → Bool
  | [] => true
  | k :: ks => !ks.contains k && noDupKeys ks

mutual
  /-- Whether every object inside a JSON value has unique keys. -/
  def JVal.uniqueKeys : JVal → Bool
    | .arr xs => JVal.uniqueKeysList xs
    | .obj kvs => noDupKeys (kvs.map Prod.fst) && JVal.uniqueKeysMembers kvs
    | _ => true

  /-- Helper for `JVal.uniqueKeys` on arrays. -/
  def JVal.uniqueKeysList : List JVal → Bool
    | [] => true
    | x :: xs => x.uniqueKeys && JVal.uniqueKeysList xs

  /-- Helper for `JVal.uniqueKeys` on object members. -/
  def JVal.uniqueKeysMembers : List (String × JVal) → Bool
    | [] => true
    | (_, x) :: xs => x.uniqueKeys && JVal.uniqueKeysMembers xs
end

/-- The JSON Schema instance kind of a value. `int` is a number with a zero
fractional part (JSON Schema 2020-12 `integer`); `frac` is any other number. -/
inductive Kind where
  | null
  | bool
  | int
  | frac
  | str
  | arr
  | obj
  deriving DecidableEq, Repr

/-- The kind of a JSON value. -/
def JVal.kind : JVal → Kind
  | .null => .null
  | .bool _ => .bool
  | .num q => if q.den = 1 then .int else .frac
  | .str _ => .str
  | .arr _ => .arr
  | .obj _ => .obj

/-- The set of kinds a schema allows (the `type` keyword). -/
structure Kinds where
  null : Bool := true
  bool : Bool := true
  int : Bool := true
  frac : Bool := true
  str : Bool := true
  arr : Bool := true
  obj : Bool := true
  deriving Repr, DecidableEq

/-- The set containing no kind. -/
def Kinds.none : Kinds := ⟨false, false, false, false, false, false, false⟩

/-- Whether a kind is in the set. -/
def Kinds.allows (t : Kinds) : Kind → Bool
  | .null => t.null
  | .bool => t.bool
  | .int => t.int
  | .frac => t.frac
  | .str => t.str
  | .arr => t.arr
  | .obj => t.obj

/-- A numeric bound. `excl` marks `exclusiveMinimum` / `exclusiveMaximum`. -/
structure Bound where
  val : Rat
  excl : Bool
  deriving Repr, DecidableEq

/-- The keywords that constrain a single value without looking inside objects.
Used for the root schema's own value and for each property schema. -/
structure Scalar where
  types : Kinds := {}
  lower : Option Bound := none
  upper : Option Bound := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  enum : Option (List Prim) := none
  deriving Repr

/-- The schema `true`. -/
def Scalar.top : Scalar := {}

/-- The schema `false`. -/
def Scalar.bot : Scalar := { types := Kinds.none }

/-- A normalized schema: the root value's constraints plus, for objects, flat
`properties`, `required` and `additionalProperties`. -/
structure Schema where
  base : Scalar := {}
  props : List (String × Scalar) := []
  required : List String := []
  additional : Scalar := {}
  deriving Repr

/-- The schema that applies to the member named `k` of an object. -/
def Schema.propSchema (s : Schema) (k : String) : Scalar :=
  (s.props.lookup k).getD s.additional

/-! ## The acceptance predicate (specification) -/

/-- A lower bound holds for a number. -/
def LowerOk : Option Bound → Rat → Prop
  | none, _ => True
  | some b, q => if b.excl = true then b.val < q else b.val ≤ q

/-- An upper bound holds for a number. -/
def UpperOk : Option Bound → Rat → Prop
  | none, _ => True
  | some b, q => if b.excl = true then q < b.val else q ≤ b.val

/-- Optional length bounds hold for a length. -/
def LenOk (lo hi : Option Nat) (n : Nat) : Prop :=
  (∀ m, lo = some m → m ≤ n) ∧ (∀ m, hi = some m → n ≤ m)

/-- A value satisfies the value-level keywords. String length is counted in
Unicode scalar values, as JSON Schema requires. -/
def ScalarAccepts (s : Scalar) (v : JVal) : Prop :=
  s.types.allows v.kind = true ∧
  (∀ q, v = .num q → LowerOk s.lower q ∧ UpperOk s.upper q) ∧
  (∀ t, v = .str t → LenOk s.minLength s.maxLength t.length) ∧
  (∀ xs, v = .arr xs → LenOk s.minItems s.maxItems xs.length) ∧
  (∀ es, s.enum = some es → ∃ p ∈ es, p.toJVal = v)

/-- A schema accepts a value. -/
def Accepts (s : Schema) (v : JVal) : Prop :=
  ScalarAccepts s.base v ∧
  ∀ kvs, v = .obj kvs →
    (∀ k ∈ s.required, ∃ x, (k, x) ∈ kvs) ∧
    (∀ k x, (k, x) ∈ kvs → ScalarAccepts (s.propSchema k) x)

/-- Every value the old schema accepts is accepted by the new schema. -/
def Compatible (old new : Schema) : Prop :=
  ∀ v, Accepts old v → Accepts new v

end SchemaFits
