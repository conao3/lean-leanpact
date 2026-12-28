# leanpact Specification, Proofs & Trust Boundary

## Supported JSON Schema Subset

Schemas default to Draft 2020-12. Set `$schema` to `http://json-schema.org/draft-07/schema#` or `https://json-schema.org/draft/2019-09/schema` for older dialects; comparisons can span drafts. [`Dialect.lean`](../Leanpact/Dialect.lean) proves the lowering rules for tuple `items`/`additionalItems`, Draft-07 `dependencies`, resolved `$ref`, and 2019-09 `$recursiveRef`/`$recursiveAnchor`.

| Category | Supported keywords |
| -------- | ------------------ |
| Types & values | `type`, `enum` (including empty `enum: []`), `const` (arbitrary JSON values) |
| Numbers | `minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `multipleOf` (exact rationals; integer tightening proved) |
| Strings | `minLength`, `maxLength`, `pattern` (verified ECMA-262 regex subset over Unicode `Char`) |
| Arrays | `minItems`, `maxItems`, `prefixItems`, `items`, `uniqueItems`, `contains`, `minContains`, `maxContains` |
| Objects | `properties`, `patternProperties`, `required`, `additionalProperties`, `minProperties`, `maxProperties`, `propertyNames`, `dependentRequired`, `dependentSchemas` |
| Composition & conditionals | `allOf`, `anyOf`, `oneOf`, `not`, `if`, `then`, `else` |
| References & scoping | `$ref`, `$anchor`, `$dynamicRef`, `$dynamicAnchor`, `$id`, `$defs`, `definitions`, offline `--registry`, guarded recursion |
| Unevaluated applicators | `unevaluatedProperties`, `unevaluatedItems` with Draft 2020-12 annotation tracking |
| Annotations (no validation effect) | `$schema`, `$comment`, `title`, `description`, `default`, `examples`, `deprecated`, `readOnly`, `writeOnly`, `format`, `contentEncoding`, `contentMediaType`, `contentSchema`, `x-*` |

### Regex, References & Conservative `unknown` Boundaries

- **Verified ECMA-262 `pattern` subset**: Exact 25-codepoint `WhiteSpace ∪ LineTerminator` set for `\s`/`\S`, LineTerminator-excluding `.`, `\t`/`\n`/`\v`/`\f`/`\r`, `\xHH`/`\uHHHH` (including surrogate pairs), `[\b]`, Unicode 17.0 `\p{Letter}`/`\p{L}`/`\P{Letter}`/`\P{L}`, and `SyntaxCharacter` escapes.
- **Conservative `unknown` (exit 2)**: Never silently drops a validation-affecting keyword. Returns `unknown` on unrecognized `$schema` URIs, unsupported regex features (backreferences, lookaround, `\b`/`\B` outside `[...]`, non-Letter `\p{...}`, mid-pattern anchors, quantifiers > `maxQuantifierRepeat = 64`, AST > `maxRegexNodes = 1024`), unresolved/remote `$ref` not in `--registry`, nonproductive cycles, `$ref` crossing nested `$id` boundaries, exponents > `maxDecimalExponent = 10000`, nesting depth > `maxSchemaDepth = 64` / `maxDepth = 512`, or expanded schema nodes > `maxSchemaNodes = 4096`.
- **Recursive documents**: Direct validation at instance depth, identical guarded recursive documents, and positive object trees referencing `"$ref": "#"` (proved by `Recursive.parsedIncludes_sound`).
- **2020-12 semantics**: `integer` means zero fractional part (`1.0` is an integer), numbers are exact rationals, and string length counts Unicode scalar values.

## Lean Library API

Add to `lakefile.toml` (Lean 4.37.1):

```toml
[[require]]
name = "leanpact"
git = "https://github.com/conao3/lean-leanpact"
rev = "v0.2.1"
```

- `Leanpact.Core`: Verified model, validator, `check`, theorems, schema constructors (`Schema.null`, `Schema.bool`, `Schema.int`, `Schema.num`, `Schema.str`, `Schema.arr`, `Schema.obj`, `Schema.enum`, `Schema.mkAtom`, and record helper `FlatSchema` with `Coe FlatSchema Schema`).
- `Leanpact`: `Leanpact.Core` plus JSON, OpenAPI, and CLI front ends.
- `Leanpact.Examples`: Kernel-evaluated example theorems.

```lean
import Leanpact.Core
open Leanpact

def ageAtLeast (n : Rat) : Schema :=
  .obj [("age", .int (min := some n))] (required := ["age"])

example : Compatible (ageAtLeast 18) (ageAtLeast 17) :=
  check_compatible_sound (by with_unfolding_all rfl)
```

## Proved Theorems

151 public theorems in [`Audit.lean`](../Audit.lean) depend only on `propext`, `Classical.choice`, and `Quot.sound` (verified by `make audit-axioms` and `leankeel`). Core theorems:

```lean
def Compatible (old new : Schema) : Prop := ∀ v, Accepts old v → Accepts new v
theorem validate_iff (s : Schema) (v : JVal) : validate s v = true ↔ Accepts s v
theorem Accepts_jsonEq {s : Schema} {v1 v2 : JVal} (heq : JVal.jsonEq v1 v2) : Accepts s v1 ↔ Accepts s v2
theorem finiteEnumSubsumes_sound {a b : Schema} (h : finiteEnumSubsumes a b = true) : Compatible a b
theorem subsumes_sound {a b : Schema} (h : subsumes a b = true) : Compatible a b
theorem scalarSub_iff (a b : Scalar) : scalarSub a b = true ↔ ∀ v, ScalarAccepts a v → ScalarAccepts b v
theorem check_exact_compatible_iff {a b : Schema} (hex : exactDomain a b = true) : check a b = .compatible ↔ Compatible a b
theorem check_exact_incompatible_iff {a b : Schema} (hex : exactDomain a b = true) (hk : WellFormedCover a) :
    (∃ w, check a b = .incompatible w ∧ MinimalWitness a b w) ↔ ¬ Compatible a b
theorem compareSchemas_sound (old new : Schema) : Change.Holds old new (compareSchemas old new)
theorem Regex.matchesB_iff (r : Regex) (s : String) : r.matchesB s = true ↔ r.Matches s.toList
theorem Regex.subsumes_sound {r1 r2 : Regex} (h : Regex.subsumes r1 r2 = true) : ∀ cs, r1.Matches cs → r2.Matches cs
theorem check_compatible_sound {old new : Schema} (h : check old new = .compatible) : Compatible old new
theorem check_incompatible_sound {old new : Schema} {w : JVal} (h : check old new = .incompatible w) : Accepts old w ∧ ¬ Accepts new w
theorem check_incompatible_uniqueKeys {old new : Schema} {w : JVal} (h : check old new = .incompatible w) : w.uniqueKeys = true
```

On exact domains (`exactDomain`: finite source covers and integer partitions without divisibility tests), every counterexample minimizes `JVal.witnessCost` globally (`"minimality":{"proven":true,"metric":"witnessCost",...}`). Outside exact domains, bounded search shrinks witnesses and re-validates them through a full JSON round trip.

## Trust Boundary & Verification Suites

Outside the Lean model (tested rather than proved): JSON parsing (`Lean.Json.parse` plus duplicate-key rejection), schema translation (`Leanpact/Json.lean`), counterexample printing/round-trip (`Leanpact/Cli.lean`), OpenAPI JSON/YAML parsing (inclusion and counterexample directions are proved via `apiRequestCompatible`/`apiResponseCompatible` and `apiResponseCases_iff`), and CLI/browser/CI adapters.

`nix develop -c make check` verifies this boundary with:
- `scripts/check_cli.py`: Cross-checks against `python-jsonschema` (`Draft202012Validator`) and Node.js ECMA-262 regex (including full `0x0000..0x10FFFF` Unicode `\p{Letter}` verification) with fuzzing.
- `scripts/check_suite.py`: Runs all **1,190 / 1,190** official Draft 2020-12 cases from JSON-Schema-Test-Suite in both `check` and `validate` modes with 0 `unknown` and 0 mismatches.
- `scripts/check_changes.py`, `check_integer.py`, `check_minimal.py`, `check_diff.py`, and `Tests.lean` (157 unit cases).
