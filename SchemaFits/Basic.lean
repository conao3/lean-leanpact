import SchemaFits.Regex

/-!
# Core model

This file defines the JSON value model, the recursive JSON Schema model, and
the acceptance predicate `Accepts`. `Accepts` is a plain logical specification:
it is written independently of the validator (`validate`) and of the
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

/-- A primitive JSON value, used by scalar `enum` and `const`. -/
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

mutual
  /-- Nesting depth of a JSON value: primitives, `[]`, and `{}` have depth `0`;
  non-empty arrays and objects have depth `1 + max child depth`. -/
  def JVal.depth : JVal → Nat
    | .arr [] => 0
    | .arr (x :: xs) => 1 + JVal.depthList (x :: xs)
    | .obj [] => 0
    | .obj (kv :: kvs) => 1 + JVal.depthMembers (kv :: kvs)
    | _ => 0

  /-- Maximum depth across array elements. -/
  def JVal.depthList : List JVal → Nat
    | [] => 0
    | x :: xs => max x.depth (JVal.depthList xs)

  /-- Maximum depth across object member values. -/
  def JVal.depthMembers : List (String × JVal) → Nat
    | [] => 0
    | (_, x) :: kvs => max x.depth (JVal.depthMembers kvs)
end

mutual
  /-- JSON Schema value equality: exact rational equality for numbers, elementwise
  equality for arrays, and key-order-independent member equality for objects. -/
  def JVal.jsonEq : JVal → JVal → Prop
    | .null, .null => True
    | .bool a, .bool b => a = b
    | .num a, .num b => a = b
    | .str a, .str b => a = b
    | .arr xs, .arr ys => JVal.jsonEqList xs ys
    | .obj a, .obj b => JVal.jsonEqObjSub a b ∧ JVal.jsonEqObjSub b a
    | _, _ => False
  termination_by a b => sizeOf a + sizeOf b

  /-- Elementwise JSON equality on arrays. -/
  def JVal.jsonEqList : List JVal → List JVal → Prop
    | [], [] => True
    | x :: xs, y :: ys => JVal.jsonEq x y ∧ JVal.jsonEqList xs ys
    | _, _ => False
  termination_by xs ys => sizeOf xs + sizeOf ys

  /-- Every `(k, x)` in `a` has a matching `(k, y)` in `b` with `jsonEq x y`. -/
  def JVal.jsonEqObjSub : List (String × JVal) → List (String × JVal) → Prop
    | [], _ => True
    | (k, x) :: rest, b => JVal.jsonEqObjHas k x b ∧ JVal.jsonEqObjSub rest b
  termination_by a b => sizeOf a + sizeOf b

  /-- There exists `(k, y)` in `b` with `jsonEq x y`. -/
  def JVal.jsonEqObjHas : String → JVal → List (String × JVal) → Prop
    | _, _, [] => False
    | k, x, (k', y) :: rest => (k = k' ∧ JVal.jsonEq x y) ∨ JVal.jsonEqObjHas k x rest
  termination_by _ x b => sizeOf x + sizeOf b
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

/-- The keywords that constrain a single scalar value without looking inside
arrays or objects. -/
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

/-- The scalar schema `true`. -/
def Scalar.top : Scalar := {}

/-- The scalar schema `false`. -/
def Scalar.bot : Scalar := { types := Kinds.none }

/-- A recursive JSON Schema 2020-12 model supporting atomic constraints (scalars,
`multipleOf`, arbitrary `enum`/`const`, arrays with `prefixItems`/`items`/
`uniqueItems`/`contains`, and objects with `properties`/`required`/
`additionalProperties`/`minProperties`/`maxProperties`/`propertyNames`/
`dependentRequired`/`dependentSchemas`), boolean combinators (`allOf`, `anyOf`,
`oneOf`, `not`), and conditionals (`if`/`then`/`else`). -/
inductive Schema where
  | atom
      (base : Scalar)
      (multipleOf : Option Rat)
      (enumAny : Option (List JVal))
      (prefixItems : List Schema)
      (items : Option Schema)
      (uniqueItems : Bool)
      (contains : Option (Schema × Nat × Option Nat))
      (props : List (String × Schema))
      (required : List String)
      (additional : Option Schema)
      (minProps : Option Nat)
      (maxProps : Option Nat)
      (propNames : Option Schema)
      (depRequired : List (String × List String))
      (depSchemas : List (String × Schema))
  | allOf (xs : List Schema)
  | anyOf (xs : List Schema)
  | oneOf (xs : List Schema)
  | not (s : Schema)
  | cond (ifS : Schema) (thenS : Option Schema) (elseS : Option Schema)
  | pattern (rx : Regex)
  | patProps (pats : List (Regex × Schema)) (knownKeys : List String) (additional : Option Schema)
  | unevalProps (inner : Schema) (u : Schema)
  | unevalItems (inner : Schema) (u : Schema)
  deriving Repr

/-- Convenience constructor for an atomic schema with default empty constraints. -/
def Schema.mkAtom
    (base : Scalar := {})
    (multipleOf : Option Rat := none)
    (enumAny : Option (List JVal) := none)
    (prefixItems : List Schema := [])
    (items : Option Schema := none)
    (uniqueItems : Bool := false)
    (contains : Option (Schema × Nat × Option Nat) := none)
    (props : List (String × Schema) := [])
    (required : List String := [])
    (additional : Option Schema := none)
    (minProps : Option Nat := none)
    (maxProps : Option Nat := none)
    (propNames : Option Schema := none)
    (depRequired : List (String × List String) := [])
    (depSchemas : List (String × Schema) := []) : Schema :=
  .atom base multipleOf enumAny prefixItems items uniqueItems contains
    props required additional minProps maxProps propNames depRequired depSchemas

/-- The schema `true` (accepts every JSON value). -/
def Schema.top : Schema := Schema.mkAtom {}

/-- The schema `false` (accepts no JSON value). -/
def Schema.bot : Schema := Schema.mkAtom Scalar.bot

instance : Inhabited Schema := ⟨Schema.top⟩

/-- Compatibility structure matching the pre-recursive flat `Schema` record layout
(`base`, `props`, `required`, `additional`). Coerces automatically to `Schema` via
`FlatSchema.toSchema`. -/
structure FlatSchema where
  base : Scalar := {}
  props : List (String × Scalar) := []
  required : List String := []
  additional : Scalar := {}
  deriving Repr

/-- The scalar schema that applies to member `k` in a `FlatSchema`. -/
def FlatSchema.propSchema (s : FlatSchema) (k : String) : Scalar :=
  (s.props.lookup k).getD s.additional

/-- Lift a `FlatSchema` into the recursive `Schema` model. -/
def FlatSchema.toSchema (s : FlatSchema) : Schema :=
  Schema.mkAtom
    (base := s.base)
    (props := s.props.map fun (k, sc) => (k, Schema.mkAtom sc))
    (required := s.required)
    (additional := some (Schema.mkAtom s.additional))

instance : Coe FlatSchema Schema := ⟨FlatSchema.toSchema⟩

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

/-- Exact rational divisibility for `multipleOf` (requires `m > 0` in valid schemas). -/
def MultipleOfOk : Option Rat → Rat → Prop
  | none, _ => True
  | some m, q => 0 < m ∧ ∃ k : Int, q = (k : Rat) * m

/-- A value satisfies the value-level scalar keywords. String length is counted in
Unicode scalar values, as JSON Schema requires. -/
def ScalarAccepts (s : Scalar) (v : JVal) : Prop :=
  s.types.allows v.kind = true ∧
  (∀ q, v = .num q → LowerOk s.lower q ∧ UpperOk s.upper q) ∧
  (∀ t, v = .str t → LenOk s.minLength s.maxLength t.length) ∧
  (∀ xs, v = .arr xs → LenOk s.minItems s.maxItems xs.length) ∧
  (∀ es, s.enum = some es → ∃ p ∈ es, p.toJVal = v)

/-- `CountSat P xs n` holds when exactly `n` elements of `xs` satisfy `P`. -/
inductive CountSat {α : Type} (P : α → Prop) : List α → Nat → Prop where
  | nil : CountSat P [] 0
  | cons_yes {x xs n} : P x → CountSat P xs n → CountSat P (x :: xs) (n + 1)
  | cons_no {x xs n} : ¬ P x → CountSat P xs n → CountSat P (x :: xs) n

/-- Whether all pairs of elements in `xs` are pairwise distinct under `JVal.jsonEq`. -/
def AllUniqueJson : List JVal → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, ¬ JVal.jsonEq x y) ∧ AllUniqueJson xs

/-- Helper: a value returned by `List.lookup` appears in the list. -/
theorem mem_of_lookup_eq_some {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p t ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      cases h
      have : k = p.1 := beq_iff_eq.1 heq
      cases p; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-- Helper: `sizeOf` of a member of a list is strictly smaller than `sizeOf` of the list. -/
theorem sizeOf_lt_of_mem {α : Type} [SizeOf α] {x : α} {xs : List α} (h : x ∈ xs) :
    sizeOf x < sizeOf xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp; omega
    · have := ih ht; simp; omega

/-- Helper: `sizeOf` of the second component of a pair in a list is strictly smaller than `sizeOf` of the list. -/
theorem sizeOf_snd_lt_of_mem {α β : Type} [SizeOf α] [SizeOf β] {a : α} {b : β}
    {xs : List (α × β)} (h : (a, b) ∈ xs) : sizeOf b < sizeOf xs := by
  have h1 := sizeOf_lt_of_mem h
  have h2 : sizeOf b < sizeOf (a, b) := by simp; omega
  omega

mutual
  /-- A schema accepts a JSON value. Defined purely logically by structural
  recursion on `Schema`, independently of `validate` and `check`. -/
  def Accepts : Schema → JVal → Prop
    | .atom base mult enumAny pref items uniq cont props req add minP maxP pnames depReq depSch, v =>
      ScalarAccepts base v ∧
      (∀ q, v = .num q → MultipleOfOk mult q) ∧
      (∀ es, enumAny = some es → ∃ e ∈ es, JVal.jsonEq v e) ∧
      (∀ xs, v = .arr xs →
        (∀ (i : Nat) s, (h : pref[i]? = some s) → ∀ x, xs[i]? = some x → Accepts s x) ∧
        (∀ s, (h : items = some s) → ∀ (i : Nat) x, pref.length ≤ i → xs[i]? = some x → Accepts s x) ∧
        (uniq = true → AllUniqueJson xs) ∧
        (∀ cs lo hi, (h : cont = some (cs, lo, hi)) →
          ∃ n, CountSat (Accepts cs) xs n ∧ LenOk (some lo) hi n)) ∧
      (∀ kvs, v = .obj kvs →
        (∀ k ∈ req, ∃ x, (k, x) ∈ kvs) ∧
        (∀ k x, (k, x) ∈ kvs → ∀ s, (h : props.lookup k = some s) → Accepts s x) ∧
        (∀ k x, (k, x) ∈ kvs → props.lookup k = none → ∀ s, (h : add = some s) → Accepts s x) ∧
        LenOk minP maxP (kvs.map Prod.fst).eraseDups.length ∧
        (∀ ps, (h : pnames = some ps) → ∀ k x, (k, x) ∈ kvs → Accepts ps (.str k)) ∧
        (∀ k rs, (k, rs) ∈ depReq → (∃ x, (k, x) ∈ kvs) → ∀ r ∈ rs, ∃ y, (r, y) ∈ kvs) ∧
        (∀ k ds, (h : (k, ds) ∈ depSch) → (∃ x, (k, x) ∈ kvs) → Accepts ds (.obj kvs)))
    | .allOf xs, v => ∀ s, (h : s ∈ xs) → Accepts s v
    | .anyOf xs, v => ∃ s : { x // x ∈ xs }, Accepts s.1 v
    | .oneOf xs, v => CountSat (fun s : { x // x ∈ xs } => Accepts s.1 v) xs.attach 1
    | .not s, v => ¬ Accepts s v
    | .cond ifS thenS elseS, v =>
      (Accepts ifS v → ∀ t, (h : thenS = some t) → Accepts t v) ∧
      (¬ Accepts ifS v → ∀ e, (h : elseS = some e) → Accepts e v)
    | .pattern rx, v =>
      ∀ t, v = .str t → rx.Matches t.toList
    | .patProps pats knownKeys add, v =>
      ∀ kvs, v = .obj kvs →
        (∀ k x, (k, x) ∈ kvs → ∀ rx s, (h : (rx, s) ∈ pats) → rx.Matches k.toList → Accepts s x) ∧
        (∀ k x, (k, x) ∈ kvs → k ∉ knownKeys →
          (∀ rx s, (rx, s) ∈ pats → ¬ rx.Matches k.toList) →
          ∀ a, (h : add = some a) → Accepts a x)
    | .unevalProps inner u, v =>
      Accepts inner v ∧
      ∀ kvs, v = .obj kvs →
        ∀ k x, (k, x) ∈ kvs → ¬ EvalProp inner v k → Accepts u x
    | .unevalItems inner u, v =>
      Accepts inner v ∧
      ∀ xs, v = .arr xs →
        ∀ (i : Nat) x, xs[i]? = some x → ¬ EvalItem inner v i → Accepts u x
  termination_by s _ => sizeOf s
  decreasing_by
    all_goals
      first
      | (have := sizeOf_lt_of_mem (List.mem_of_getElem? h); simp; omega)
      | (have := sizeOf_snd_lt_of_mem (mem_of_lookup_eq_some h); simp; omega)
      | (have := sizeOf_snd_lt_of_mem h; simp; omega)
      | (have := sizeOf_lt_of_mem h; simp; omega)
      | (have := sizeOf_lt_of_mem ‹_›; simp; omega)
      | (have := sizeOf_lt_of_mem s.2; simp; omega)
      | (subst h; simp; try omega)
      | (simp; try omega)

  /-- Draft 2020-12 object property evaluation annotation: whether evaluating `s`
  on `v` marks object key `k` as evaluated (assuming `s` succeeds on `v`). -/
  def EvalProp : Schema → JVal → String → Prop
    | .atom _ _ _ _ _ _ _ props _ add _ _ _ _ depSch, v, k =>
      (props.lookup k).isSome = true ∨
      add.isSome = true ∨
      ∃ kvs, v = .obj kvs ∧
        ∃ p : { x // x ∈ depSch }, (∃ y, (p.1.1, y) ∈ kvs) ∧ Accepts p.1.2 v ∧ EvalProp p.1.2 v k
    | .allOf xs, v, k => ∃ s : { x // x ∈ xs }, Accepts s.1 v ∧ EvalProp s.1 v k
    | .anyOf xs, v, k => ∃ s : { x // x ∈ xs }, Accepts s.1 v ∧ EvalProp s.1 v k
    | .oneOf xs, v, k => ∃ s : { x // x ∈ xs }, Accepts s.1 v ∧ EvalProp s.1 v k
    | .not _, _, _ => False
    | .cond ifS thenS elseS, v, k =>
      (Accepts ifS v ∧ (EvalProp ifS v k ∨
        match thenS with | some t => Accepts t v ∧ EvalProp t v k | none => False)) ∨
      (¬ Accepts ifS v ∧
        match elseS with | some e => Accepts e v ∧ EvalProp e v k | none => False)
    | .pattern _, _, _ => False
    | .patProps pats _ add, _, k =>
      add.isSome = true ∨ ∃ p ∈ pats, p.1.Matches k.toList
    | .unevalProps _ _, _, _ => True
    | .unevalItems inner _, v, k => EvalProp inner v k
  termination_by s _ _ => sizeOf s
  decreasing_by
    all_goals
      first
      | (have h1 := sizeOf_lt_of_mem p.2; have h2 : sizeOf p.1.2 < sizeOf p.1 := by cases p.1; simp; omega
         simp; omega)
      | (have := sizeOf_lt_of_mem s.2; simp; omega)
      | (simp; try omega)

  /-- Draft 2020-12 array item evaluation annotation: whether evaluating `s` on `v`
  marks array index `i` as evaluated (assuming `s` succeeds on `v`). -/
  def EvalItem : Schema → JVal → Nat → Prop
    | .atom _ _ _ pref items _ cont _ _ _ _ _ _ _ _, v, i =>
      i < pref.length ∨
      items.isSome = true ∨
      match cont with
      | some (cs, _, _) => ∃ xs, v = .arr xs ∧ ∃ x, xs[i]? = some x ∧ Accepts cs x
      | none => False
    | .allOf xs, v, i => ∃ s : { x // x ∈ xs }, Accepts s.1 v ∧ EvalItem s.1 v i
    | .anyOf xs, v, i => ∃ s : { x // x ∈ xs }, Accepts s.1 v ∧ EvalItem s.1 v i
    | .oneOf xs, v, i => ∃ s : { x // x ∈ xs }, Accepts s.1 v ∧ EvalItem s.1 v i
    | .not _, _, _ => False
    | .cond ifS thenS elseS, v, i =>
      (Accepts ifS v ∧ (EvalItem ifS v i ∨
        match thenS with | some t => Accepts t v ∧ EvalItem t v i | none => False)) ∨
      (¬ Accepts ifS v ∧
        match elseS with | some e => Accepts e v ∧ EvalItem e v i | none => False)
    | .pattern _, _, _ => False
    | .patProps _ _ _, _, _ => False
    | .unevalProps inner _, v, i => EvalItem inner v i
    | .unevalItems _ _, _, _ => True
  termination_by s _ _ => sizeOf s
  decreasing_by
    all_goals
      first
      | (have := sizeOf_lt_of_mem s.2; simp; omega)
      | (simp; try omega)
end

/-- Every value the old schema accepts is accepted by the new schema. -/
def Compatible (old new : Schema) : Prop :=
  ∀ v, Accepts old v → Accepts new v

end SchemaFits
