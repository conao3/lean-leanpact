import Lean.Data.Json
import SchemaFits.Check

/-!
# JSON and JSON Schema front end (unverified boundary)

This file converts parsed JSON (`Lean.Json`) into the verified model and back.
It is **not** covered by the main theorems: the theorems speak about
`SchemaFits.Schema` and `SchemaFits.JVal`, and this file is trusted to map JSON
Schema 2020-12 documents onto them faithfully. The CLI tests and the
cross-check against an independent validator exercise this boundary.

The translation is conservative: any keyword it does not understand is
reported as unsupported, and the CLI then answers `unknown` instead of
ignoring the keyword.
-/

open Lean

namespace SchemaFits.JsonFront

/-- Maximum decimal exponent allowed when converting between JSON numbers and `Rat`
to prevent out-of-memory blowups on extreme exponents. -/
def maxDecimalExponent : Nat := 10000

/-- Strip all factors of `p` from `n`, returning `(count, remainder)`. -/
def stripFactor (p : Nat) (n : Nat) : Nat × Nat :=
  let rec go (fuel : Nat) (acc : Nat) (cur : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (acc, cur)
    | fuel' + 1 =>
      if p > 1 && cur > 0 && cur % p == 0 then go fuel' (acc + 1) (cur / p)
      else (acc, cur)
  go (Nat.log2 n + 1) 0 n

/-- The exact value of a JSON number. Returns `none` if the exponent exceeds
`maxDecimalExponent` (to guard against resource exhaustion). -/
def ratOfJsonNumber? (n : JsonNumber) : Option Rat :=
  if n.exponent > maxDecimalExponent then none
  else some ((n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat))

/-- The exact value of a JSON number (for bounded exponents). -/
def ratOfJsonNumber (n : JsonNumber) : Rat :=
  (n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat)

/-- A JSON number for a rational, if it has a finite decimal expansion within
`maxDecimalExponent`. -/
def jsonNumberOfRat (q : Rat) : Option JsonNumber :=
  let (c2, r1) := stripFactor 2 q.den
  let (c5, r2) := stripFactor 5 r1
  if r2 != 1 then none
  else
    let e := max c2 c5
    if e > maxDecimalExponent then none
    else
      let scale := 10 ^ e
      some { mantissa := q.num * ((scale / q.den : Nat) : Int), exponent := e }

/-- Convert parsed JSON into the model. `fuel` bounds the nesting depth. -/
def toJVal : Nat → Json → Except String JVal
  | 0, _ => throw "JSON nesting is too deep"
  | fuel + 1, j =>
    match j with
    | .null => pure .null
    | .bool b => pure (.bool b)
    | .num n =>
      match ratOfJsonNumber? n with
      | some q => pure (.num q)
      | none => throw s!"JSON number exponent {n.exponent} exceeds limit {maxDecimalExponent}"
    | .str s => pure (.str s)
    | .arr xs => JVal.arr <$> xs.toList.mapM (toJVal fuel)
    | .obj kvs => JVal.obj <$> kvs.toList.mapM (fun p => do pure (p.1, ← toJVal fuel p.2))

mutual
  /-- Convert a model value back to JSON. Fails only for numbers without a
  finite decimal expansion. -/
  def ofJVal : JVal → Option Json
    | .null => some .null
    | .bool b => some (.bool b)
    | .num q => (jsonNumberOfRat q).map Json.num
    | .str s => some (.str s)
    | .arr xs => (fun ys => Json.arr ys.toArray) <$> ofJVals xs
    | .obj kvs => Json.mkObj <$> ofMembers kvs

  /-- Convert a list of values. -/
  def ofJVals : List JVal → Option (List Json)
    | [] => some []
    | x :: xs => do pure ((← ofJVal x) :: (← ofJVals xs))

  /-- Convert a list of members. -/
  def ofMembers : List (String × JVal) → Option (List (String × Json))
    | [] => some []
    | (k, x) :: xs => do pure ((k, ← ofJVal x) :: (← ofMembers xs))
end

/-- The schema parser's monad: errors are invalid input, the state collects
the JSON Pointers of unsupported keywords. -/
abbrev P := StateT (Array String) (Except String)

/-- Record an unsupported keyword. -/
def unsupported (path : String) : P Unit := modify (·.push path)

/-- Escape a JSON Pointer reference token. -/
def escapeToken (s : String) : String :=
  (s.replace "~" "~0").replace "/" "~1"

/-- Keywords that carry no validation meaning in JSON Schema 2020-12 when no
`$ref` is used (annotations, identifiers and definitions). -/
def annotationKeywords : List String :=
  ["$id", "$anchor", "$comment", "$defs", "definitions", "title", "description",
   "default", "examples", "deprecated", "readOnly", "writeOnly", "format",
   "contentEncoding", "contentMediaType", "contentSchema"]

/-- The meta-schema URIs accepted in `$schema`. -/
def draft2020 : List String :=
  ["https://json-schema.org/draft/2020-12/schema", "https://json-schema.org/draft/2020-12/schema#"]

/-- The kinds named by one `type` entry. -/
def kindsOfName (path : String) : String → P Kinds
  | "null" => pure { Kinds.none with null := true }
  | "boolean" => pure { Kinds.none with bool := true }
  | "integer" => pure { Kinds.none with int := true }
  | "number" => pure { Kinds.none with int := true, frac := true }
  | "string" => pure { Kinds.none with str := true }
  | "array" => pure { Kinds.none with arr := true }
  | "object" => pure { Kinds.none with obj := true }
  | other => throw s!"{path}: unknown type name {other.quote}"

/-- Union of kind sets. -/
def Kinds.union (a b : Kinds) : Kinds :=
  ⟨a.null || b.null, a.bool || b.bool, a.int || b.int, a.frac || b.frac, a.str || b.str,
   a.arr || b.arr, a.obj || b.obj⟩

/-- Parse the `type` keyword. -/
def parseType (path : String) : Json → P Kinds
  | .str s => kindsOfName path s
  | .arr xs => do
    if xs.isEmpty then throw s!"{path}: type must not be an empty array"
    let mut t := Kinds.none
    let mut seen : List String := []
    for x in xs do
      match x with
      | .str s =>
        if seen.contains s then throw s!"{path}: duplicate type entry {s.quote}"
        seen := seen ++ [s]
        t := Kinds.union t (← kindsOfName path s)
      | _ => throw s!"{path}: type entries must be strings"
    pure t
  | _ => throw s!"{path}: type must be a string or an array of strings"

/-- Parse a primitive `enum`/`const` value; arrays and objects are unsupported. -/
def parsePrim (path : String) : Json → P (Option Prim)
  | .null => pure (some .null)
  | .bool b => pure (some (.bool b))
  | .num n => pure (some (.num (ratOfJsonNumber n)))
  | .str s => pure (some (.str s))
  | _ => do unsupported path; pure none

/-- Intersect an existing `enum` constraint with a new one. -/
def meetEnum : Option (List Prim) → List Prim → List Prim
  | none, ys => ys
  | some xs, ys => xs.filter (· ∈ ys)

/-- Combine two lower bounds into the stronger one. -/
def meetLower : Option Bound → Bound → Bound
  | none, y => y
  | some x, y =>
    if x.val < y.val then y else if y.val < x.val then x else ⟨x.val, x.excl || y.excl⟩

/-- Combine two upper bounds into the stronger one. -/
def meetUpper : Option Bound → Bound → Bound
  | none, y => y
  | some x, y =>
    if y.val < x.val then y else if x.val < y.val then x else ⟨x.val, x.excl || y.excl⟩

/-- Parse a number-valued keyword. -/
def parseNum (path : String) : Json → P Rat
  | .num n => pure (ratOfJsonNumber n)
  | _ => throw s!"{path}: expected a number"

/-- Parse a non-negative-integer-valued keyword. -/
def parseNat (path : String) (j : Json) : P Nat := do
  let q ← parseNum path j
  if q.den = 1 ∧ 0 ≤ q.num then pure q.num.toNat
  else throw s!"{path}: expected a non-negative integer"

/-- Keywords handled by `parseSchema` at the root rather than here. -/
def objectKeywords : List String := ["properties", "required", "additionalProperties"]

/-- Parse the value-level keywords of a schema object. With `root`, the
object keywords are left to the caller and `$schema` is checked. -/
def parseScalarObj (path : String) (kvs : List (String × Json)) (root : Bool) : P Scalar := do
  let mut s : Scalar := {}
  for (k, v) in kvs do
    let p := path ++ "/" ++ escapeToken k
    match k with
    | "type" => s := { s with types := ← parseType p v }
    | "enum" =>
      match v with
      | .arr xs =>
        let mut ps : List Prim := []
        let mut ok := true
        for x in xs do
          match ← parsePrim p x with
          | some e => ps := ps ++ [e]
          | none => ok := false
        if ok then s := { s with enum := some (meetEnum s.enum ps) }
      | _ => throw s!"{p}: enum must be an array"
    | "const" =>
      match ← parsePrim p v with
      | some e => s := { s with enum := some (meetEnum s.enum [e]) }
      | none => pure ()
    | "minimum" => s := { s with lower := some (meetLower s.lower ⟨← parseNum p v, false⟩) }
    | "exclusiveMinimum" =>
      s := { s with lower := some (meetLower s.lower ⟨← parseNum p v, true⟩) }
    | "maximum" => s := { s with upper := some (meetUpper s.upper ⟨← parseNum p v, false⟩) }
    | "exclusiveMaximum" =>
      s := { s with upper := some (meetUpper s.upper ⟨← parseNum p v, true⟩) }
    | "minLength" => s := { s with minLength := some (← parseNat p v) }
    | "maxLength" => s := { s with maxLength := some (← parseNat p v) }
    | "minItems" => s := { s with minItems := some (← parseNat p v) }
    | "maxItems" => s := { s with maxItems := some (← parseNat p v) }
    | "$schema" =>
      match v with
      | .str uri => if !(root && draft2020.contains uri) then unsupported p
      | _ => throw s!"{p}: $schema must be a string"
    | _ =>
      if root && k ∈ objectKeywords then pure ()
      else if k ∈ annotationKeywords || k.startsWith "x-" then pure ()
      else unsupported p
  pure s

/-- Parse a property or `additionalProperties` schema. -/
def parseSubschema (path : String) : Json → P Scalar
  | .bool true => pure Scalar.top
  | .bool false => pure Scalar.bot
  | .obj m => parseScalarObj path m.toList false
  | _ => throw s!"{path}: a schema must be an object or a boolean"

/-- Parse a root schema. -/
def parseSchemaM : Json → P Schema
  | .bool true => pure {}
  | .bool false => pure { base := Scalar.bot }
  | .obj m => do
    let kvs := m.toList
    let base ← parseScalarObj "#" kvs true
    let mut s : Schema := { base }
    for (k, v) in kvs do
      match k with
      | "properties" =>
        match v with
        | .obj pm =>
          let mut props := []
          for (name, ps) in pm.toList do
            props := props ++ [(name, ← parseSubschema ("#/properties/" ++ escapeToken name) ps)]
          s := { s with props }
        | _ => throw "#/properties: must be an object"
      | "required" =>
        match v with
        | .arr xs =>
          let mut req := []
          for x in xs do
            match x with
            | .str name =>
              if req.contains name then throw s!"#/required: duplicate entry {name.quote}"
              req := req ++ [name]
            | _ => throw "#/required: entries must be strings"
          s := { s with required := req }
        | _ => throw "#/required: must be an array"
      | "additionalProperties" =>
        s := { s with additional := ← parseSubschema "#/additionalProperties" v }
      | _ => pure ()
    pure s
  | _ => throw "#: a schema must be an object or a boolean"

/-- Parse a root schema, returning the schema and the unsupported keywords.
The schema is only meaningful when the unsupported list is empty. -/
def parseSchema (j : Json) : Except String (Schema × Array String) :=
  (parseSchemaM j).run #[]

end SchemaFits.JsonFront
