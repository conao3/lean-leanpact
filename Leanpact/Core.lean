import Leanpact.Compare

/-!
# Verified core

`import Leanpact.Core` provides the model, the validator, the compatibility check
and their theorems, without the unverified JSON, OpenAPI and command-line front
ends. The constructors below build common schemas without spelling out `Scalar`
and `Kinds`. Combine them with `Schema.allOf`, `Schema.anyOf`, `Schema.oneOf`
and `Schema.not`, or use `Schema.mkAtom` for the remaining keywords.
-/

namespace Leanpact

/-- `{"type": "null"}`. -/
def Schema.null : Schema := .mkAtom { types := { Kinds.none with null := true } }

/-- `{"type": "boolean"}`. -/
def Schema.bool : Schema := .mkAtom { types := { Kinds.none with bool := true } }

/-- `{"type": "integer"}` with optional inclusive `minimum` and `maximum`. -/
def Schema.int (min max : Option Rat := none) : Schema :=
  .mkAtom {
    types := { Kinds.none with int := true }
    lower := min.map (⟨·, false⟩)
    upper := max.map (⟨·, false⟩) }

/-- `{"type": "number"}` with optional inclusive `minimum` and `maximum`. -/
def Schema.num (min max : Option Rat := none) : Schema :=
  .mkAtom {
    types := { Kinds.none with int := true, frac := true }
    lower := min.map (⟨·, false⟩)
    upper := max.map (⟨·, false⟩) }

/-- `{"type": "string"}` with optional `minLength` and `maxLength`. -/
def Schema.str (minLength maxLength : Option Nat := none) : Schema :=
  .mkAtom { types := { Kinds.none with str := true }, minLength, maxLength }

/-- `{"type": "array"}` with optional `items`, `minItems` and `maxItems`. -/
def Schema.arr (items : Option Schema := none) (minItems maxItems : Option Nat := none) : Schema :=
  .mkAtom (base := { types := { Kinds.none with arr := true }, minItems, maxItems }) (items := items)

/-- `{"type": "object"}` with `properties`, `required` and optional
`additionalProperties`. Use `Schema.bot` as `additional` to close the object. -/
def Schema.obj (props : List (String × Schema) := []) (required : List String := [])
    (additional : Option Schema := none) : Schema :=
  .mkAtom (base := { types := { Kinds.none with obj := true } })
    (props := props) (required := required) (additional := additional)

/-- `{"enum": values}`. A single value expresses `const`. -/
def Schema.enum (values : List JVal) : Schema := .mkAtom (enumAny := some values)

end Leanpact
