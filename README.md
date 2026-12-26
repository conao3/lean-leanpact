<p align="center">
  <img src="docs/assets/banner.png" alt="leanpact: Prove JSON Schema compatibility in Lean 4 or get a counterexample" width="880">
</p>

<p align="center"><strong>A Lean 4 library and CLI that proves JSON Schema changes backward compatible, or hands you a request that breaks</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanpact/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanpact/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leanpact" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
</p>

<p align="center">
  <a href="https://sample.conao3.com/leanpact/">Live demo</a> |
  <a href="#try-the-cli">Try the CLI</a> |
  <a href="docs/playground.md">Playground</a> |
  <a href="docs/openapi.md">OpenAPI</a> |
  <a href="docs/distribution.md">GitHub Action &amp; packages</a> |
  <a href="#supported-subset">Supported subset</a> |
  <a href="#what-is-proved">What is proved</a> |
  <a href="#trust-boundary">Trust boundary</a> |
  <a href="#development">Development</a>
</p>

# Does your new schema still accept every old request?

Tightening a bound or adding an optional typed field can silently break clients
that already send valid JSON. leanpact compares two JSON Schemas, `old` and
`new`, and proves in Lean 4 whether every JSON instance accepted by `old` is
still accepted by `new` (or hands you a concrete request that breaks).

Suppose `old.json` requires `age >= 17` and `new.json` raises it to `18`:

```json
// old.json
{ "$schema": "https://json-schema.org/draft/2020-12/schema", "type": "object",
  "properties": { "age": { "type": "integer", "minimum": 17 } }, "required": ["age"] }

// new.json
{ "$schema": "https://json-schema.org/draft/2020-12/schema", "type": "object",
  "properties": { "age": { "type": "integer", "minimum": 18 } }, "required": ["age"] }
```

Run one command to check backward compatibility:

```console
$ npx @conao3/leanpact check old.json new.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"age":17}
reason: number is below the inclusive minimum (new #/properties/age/minimum, instance #/age); expected: 18; actual: 17
```

Every comparison returns one of three verdicts:

* **compatible**: proved for the supported JSON Schema subset.
* **incompatible**: you get a concrete JSON instance that `old` accepts and
  `new` rejects, such as `{"age": 17}` after raising a minimum age from 17
  to 18.
* **unknown**: a schema uses a keyword outside the supported subset, or
  neither a proof nor a counterexample was found. leanpact never guesses.

**Can adding an optional field break clients?** Suppose the old schema
accepts any object. The new one adds an optional string called `nickname`.
An existing client may already send `{"nickname":null}`. leanpact finds that
request and points to `/properties/nickname/type`.

[![Compare two editable schemas and inspect a breaking request](playground/preview.png)](docs/playground.md)

Try it in your browser at [sample.conao3.com/leanpact/](https://sample.conao3.com/leanpact/),
which runs the Lean checker compiled to WebAssembly inside a browser Web Worker
with no server round trip. To run the native Lean CLI executable behind a local
HTTP UI instead, run `nix run github:conao3/lean-leanpact#playground` and open
[the local playground](http://127.0.0.1:8765/). Try **Both directions** to see
values gained and lost, or **OpenAPI** to compare operations.

Lean checks the soundness of the core verdicts and witnesses.
See [what is proved](#what-is-proved) and [the trust boundary](#trust-boundary)
for the distinction between the model and its input formats.

## Try the CLI

Install from the npm registry with Node.js 22+ and `tar` available on supported
prebuilt targets (`linux-x64`, `darwin-arm64`, `win32-x64`):

```sh
npm install -g @conao3/leanpact
leanpact check old.json new.json
```

For a one-off run, use `npx @conao3/leanpact --version`. On first use the
package downloads and verifies the SHA-256 checksum of the native binary from
GitHub Releases. Other OS/CPU combinations (such as `linux-arm64` or
`darwin-x64`) can build from source with Nix or Lake.
See [CLI installation](docs/distribution.md#cli-installation) for offline
archives, SHA256SUMS and the Homebrew formula.

With Nix:

```sh
nix run github:conao3/lean-leanpact -- check old.json new.json
```

From a clone (`nix run . -- ...`), with the examples in [`examples/`](examples):

```console
$ nix run . -- check examples/age-17.json examples/age-18.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"age":17}
reason: number is below the inclusive minimum (new #/properties/age/minimum, instance #/age); expected: 18; actual: 17
$ echo $?
1

$ nix run . -- check examples/age-18.json examples/age-17.json
compatible: every instance accepted by the old schema is accepted by the new schema
$ echo $?
0

$ nix run . -- check examples/user-v1.json examples/user-v2-required-email.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"id":1}
reason: required property 'email' is missing (new #/required, instance #); expected: "email"; actual: ["id"]

$ nix run . -- check examples/user-v1.json examples/user-v2-closed.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"extra":null,"id":1}
reason: additional property 'extra' is not allowed (new #/additionalProperties, instance #/extra); expected: false; actual: null

$ nix run . -- check examples/unevaluated.json examples/user-v1.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {}
reason: required property 'id' is missing (new #/required, instance #); expected: "id"; actual: []
$ echo $?
1

$ nix run . -- check examples/unsupported-regex.json examples/user-v1.json
unknown: a schema uses keywords outside the supported subset
unsupported in old: #/properties/email/pattern (regex outside verified subset)
$ echo $?
2
```

You can also validate a single JSON instance directly against a schema with
`validate` (using the verified executable validator), and pass an explicit
offline URI-to-schema registry JSON file (`{ "https://...": <schema>, ... }`)
via `--registry FILE` (no network fetching ever occurs):

```console
$ nix run . -- validate [--json] [--registry FILE] SCHEMA.json INSTANCE.json
$ nix run . -- check [--json] [--registry FILE] OLD.json NEW.json
```

### See what changed in both directions

```console
$ nix run . -- diff examples/age-18.json examples/age-17.json
widened: all old values still fit, and the new schema accepts more
old → new: compatible
new → old: incompatible
  counterexample: {"age":17}
  number is below the inclusive minimum (rejecting schema #/properties/age/minimum)
```

Use `check` to allow widening. Use `diff` to require equivalence. With
`diff --json [--registry FILE] OLD NEW`, inspect `forward` (old to new),
`reverse` (new to old), and `change`.

| Change | Meaning | Exit |
| --- | --- | --- |
| `equivalent` | Both inclusions proved | 0 |
| `widened` / `narrowed` | Strict inclusion proved, with a witness in the other direction | 1 |
| `incomparable` | One value gained and another lost | 1 |
| `different` | A witness proves a change while one direction remains open | 1 |
| `unknown` | Neither a change nor equivalence established | 2 |
| `error` | Invalid input | 3 |

For example, changing the integer range 10–20 to 15–25 loses `10` and gains
`21`. Both are certified minima. Try this in the playground under **Both directions**.

### Compare OpenAPI contracts

```sh
nix run . -- openapi examples/openapi/pets-old.yaml examples/openapi/pets-new.json
```

The example raises the minimum value of the `limit` query parameter on
`POST /pets`. A client sending `0` would break. Requests must widen or stay
the same. Responses must narrow or stay the same so existing clients can
still read them. Use `--json` for findings by operation, direction and location.
You can also compare an OpenAPI 3.0 contract to a 3.1 contract. The
[nullable example](docs/openapi.md#try-two-changes) shows a request that
breaks when migrating a required body that accepts `null` to a plain string.

### Check a pull request

The [GitHub Action](docs/distribution.md#check-pull-requests) compares two
workspace files, writes the result to the job summary and can update one
comment on a same-repository pull request. Its `fail-on` input selects whether
`unknown` fails the step, and `registry` supplies external schemas. It needs a
published native release. Choose a version from [GitHub Releases](https://github.com/conao3/lean-leanpact/releases).

### Output for CI

`--json` prints exactly one JSON object on stdout:

```console
$ nix run . -- check --json examples/age-17.json examples/age-18.json | jq .
{
  "counterexample": {
    "age": 17
  },
  "diagnostic": {
    "actual": 17,
    "expected": 18,
    "instancePointer": "/age",
    "keyword": "minimum",
    "newAccepted": false,
    "oldAccepted": true,
    "precise": true,
    "reason": "number is below the inclusive minimum",
    "schemaPointer": "/properties/age/minimum"
  },
  "message": "the old schema accepts this instance but the new schema rejects it",
  "result": "incompatible"
}
```

For a breaking request, `diagnostic.schemaPointer` addresses the new schema
and `instancePointer` addresses the witness. Both use RFC 6901, where the
empty string denotes the root. When `precise` is false, these pointers are
null. Explanations never decide a verdict. For `unknown`, inspect `reasonCode`
and, when present, the `unsupported.old` and `unsupported.new` lists.
For `validate`, `unsupported.new` lists the schema and `unsupported.old` the
instance. A registry over a resource limit is also listed in `unsupported.old`.
Text output names the document instead: `unsupported in schema:`,
`unsupported in instance:` or `unsupported in registry:`.

Each command keeps its JSON structure when `result` is `"error"`. `diff` reports
`change`, `forward` and `reverse`, and `openapi` reports `operationCounts` and
`findings`. If a failure prevents the comparison, `forward` and `reverse` both
carry it, the operation counts are zero and `findings` is empty.

| Exit | JSON `result`  | `check OLD NEW` meaning                                                 | `validate SCHEMA INSTANCE` meaning                                      |
| ---- | -------------- | ----------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| 0    | `compatible`   | Proved: every instance of OLD is an instance of NEW                     | Valid: INSTANCE is accepted by SCHEMA (`"instance is valid under the schema"`) |
| 1    | `incompatible` | `counterexample` is accepted by OLD and rejected by NEW                 | Invalid: INSTANCE is rejected by SCHEMA (no `counterexample` field)     |
| 2    | `unknown`      | Unsupported keywords (JSON Pointers), resource limit, or no verdict     | Unsupported keywords (JSON Pointers) or resource limit                  |
| 3    | `error`        | Bad arguments, unreadable file, invalid JSON, or an invalid schema      | Bad arguments, unreadable file, invalid JSON, or an invalid schema      |

Input errors (exit 3) are kept apart from `unknown` (exit 2), so a CI job can
fail on broken input while treating `unknown` as a warning or a failure, as it
prefers. The GitHub Action exposes this choice as `fail-on`.

When `result` is `"unknown"`, `reasonCode` classifies why no proof or
counterexample was returned:

| `reasonCode` | Meaning |
| ------------ | ------- |
| `unsupported-keyword` | A schema or instance uses a keyword, `$schema` dialect, or regex feature outside the verified subset (`unsupported.old` / `unsupported.new` list the JSON Pointers) |
| `reference` | A `$ref`, `$dynamicRef`, or `$anchor` could not be resolved offline, crossed a nested `$id` resource boundary, or used recursion whose inclusion was not established |
| `resource-limit` | Input or expansion exceeded a defensive limit (exponent, nesting depth, regex AST/quantifier bound, or total schema node budget) |
| `witness-serialization` | A candidate counterexample could not be printed or failed round-trip JSON re-parsing and re-validation |
| `inconclusive` | Both schemas translated into the verified model, but bounded search neither proved inclusion nor found a counterexample |

## Schema gate

Export the old and new contracts as JSON Schema from leandantic,
clojure-clantic, python-cydantic or lean-leanbolt. The exporters can differ.
`gate` uses the same old-to-new inclusion proof, witness checks, offline
`--registry` support and [schema subset](#supported-subset) as `check`.
Only a proof of compatibility passes the gate.

```sh
leanpact gate --json --verify-cmd 'python3 examples/decode_new.py' old.json new.json
```

When a counterexample exists, Leanpact runs the optional trusted command
once via `sh -c`. The decoder reads one JSON value followed by a newline
and EOF on standard input. Its stdout and stderr are discarded. Reserve
exit 1 for a decoding rejection and map unexpected failures to exit 2 or
higher. The [example adapter](examples/decode_new.py) tests the newly
required email field on payloads accepted by [user-v1](examples/user-v1.json).

| Decoder exit | JSON `decoder.result` | Gate exit |
| --- | --- | --- |
| 0 | `accepted` | 1 |
| 1 | `rejected` | 1 |
| Other | `error` | 3 |

The report includes `decoder.exitCode` when the command completes and
retains `counterexample` even on decoder failure. A rejection confirms
the behavior of that decoder on this payload. Acceptance leaves the
schema incompatibility intact. Without a witness the decoder is skipped
and the standard `check` exit codes apply.

### Composite GitHub Action

Use [actions/schema-gate](actions/schema-gate/action.yml) on a runner
with Bash, Python 3 and a gate-capable `leanpact` on PATH or supplied
via the `leanpact` input. For example, in a checkout of this repository
with the pinned Lean toolchain installed, run these job steps.

```yaml
- run: lake build leanpact
- uses: ./actions/schema-gate
  with:
    leanpact: .lake/build/bin/leanpact
    old: examples/user-v1.json
    new: examples/user-v2-required-email.json
    verify-cmd: python3 examples/decode_new.py
```

For other repositories use
`conao3/lean-leanpact/actions/schema-gate@<commit-sha>`. Omit
`verify-cmd` for schema-only checks. Only run trusted decoder code and
commands. Set a job timeout appropriate for the decoder.

The action writes a Markdown job summary and exposes `summary`, `result`
and `artifact-id` outputs. A nonzero gate exit fails the step. When a
witness exists, the `leanpact-counterexample` artifact contains the full
JSON report in `counterexample.json`. Read its `counterexample` field
to replay the payload. Use distinct `artifact-name` inputs for multiple
gates in a workflow run.

## Supported subset

Schemas default to Draft 2020-12. Set `$schema` to
`http://json-schema.org/draft-07/schema#` or
`https://json-schema.org/draft/2019-09/schema` for the older dialects.
Each document uses its own dialect, so comparisons can span drafts.

* Draft-07 `definitions` and 2019-09 `$defs` retain their original pointer paths.
  Draft-07 `$ref` ignores siblings. In 2019-09 siblings apply alongside the
  referenced schema. If the static target of `"$recursiveRef": "#"` has
  `"$recursiveAnchor": true`, the reference selects the outermost resource
  with that anchor in the dynamic scope, skipping unanchored resources.
  Otherwise it keeps the static target. The guarded recursion limits below apply.
* Both older drafts translate tuple `items` into `prefixItems` and apply
  `additionalItems` to the tail. Without a tuple, `additionalItems` has no effect.
  Draft-07 `dependencies` splits into `dependentRequired` for string arrays and
  `dependentSchemas` for schemas.
* [Dialect.lean](Leanpact/Dialect.lean) proves the typed lowering rules for
  tuples, dependencies, resolved references and recursive scope selection.
  JSON decoding and URI resolution remain part of the trusted front end.

A Draft 2020-12 schema may be `true`, `false`, or a nested object using these keywords.

| Category | Supported keywords |
| -------- | ------------------ |
| Types & values | `type` (string or array of unique types), `enum` (including empty `enum: []`, denoting the empty language), `const` (arbitrary JSON values, including arrays and objects) |
| Numbers | `minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `multipleOf` (exact rationals; integer tightening such as `exclusiveMinimum: 0` ≡ `minimum: 1` is proved) |
| Strings | `minLength`, `maxLength`, `pattern` (verified ECMA-262 regular-expression subset over Unicode `Char`; details below) |
| Arrays | `minItems`, `maxItems`, `prefixItems`, `items`, `uniqueItems`, `contains`, `minContains`, `maxContains` |
| Objects | `properties` (recursively nested), `patternProperties`, `required`, `additionalProperties` (full interaction with `properties` + `patternProperties`), `minProperties`, `maxProperties`, `propertyNames`, `dependentRequired`, `dependentSchemas` |
| Composition & conditionals | `allOf`, `anyOf`, `oneOf`, `not`, `if`, `then`, `else` |
| References & scoping | `$ref`, `$anchor`, `$dynamicRef`, `$dynamicAnchor`, `$id`, `$defs`, `definitions`, offline `--registry` maps, and guarded recursion (details below) |
| Unevaluated applicators | `unevaluatedProperties` and `unevaluatedItems` with Draft 2020-12 annotation tracking across applicators, composition, conditionals, references, and nested `unevaluated*` |
| Annotations (no validation effect) | `$schema`, `$comment`, `title`, `description`, `default`, `examples`, `deprecated`, `readOnly`, `writeOnly`, `format` (annotation by default in 2020-12), `contentEncoding`, `contentMediaType`, `contentSchema`, `x-*` extensions |

Details for `Strings` and `References & scoping`:

* **Verified ECMA-262 `pattern` subset**: operates over Unicode `Char` with the
  exact 25-codepoint `WhiteSpace ∪ LineTerminator` set for `\s`/`\S`,
  LineTerminator-excluding `.`, escapes `\t`/`\n`/`\v`/`\f`/`\r`,
  fixed-width hex escapes `\xHH` and `\uHHHH` (including UTF-16 surrogate pairs)
  inside and outside classes, class backspace `[\b]`, Unicode 17.0 `General_Category=Letter`
  (`\p{Letter}`/`\p{L}`/`\P{Letter}`/`\P{L}`), and `SyntaxCharacter` identity
  escapes.
* **References and resource scoping**: supports local JSON Pointer `$ref` (`#`
  and `#/...` with RFC 6901 `~0`/`~1` and URI percent-decoding), local
  `$anchor`, Draft 2020-12 `$dynamicRef`/`$dynamicAnchor` dynamic scopes,
  in-document embedded `$id` schema resources (RFC 3986 URI resolution) with
  nested `$id` scoping, explicit offline `--registry` URI-to-schema maps (no
  network fetching), `$defs` / `definitions`, sibling keywords alongside
  `$ref`/`$dynamicRef`, and productive recursive `$ref`/`$dynamicRef`
  specialized at instance depth for `validate` and finite `const`/`enum`
  sources.

When the inner schemas agree structurally, both sides evaluate the same
properties and array positions. The checker can prove inclusion by comparing
the two `unevaluatedProperties` or `unevaluatedItems` schemas. In the opposite
direction it tries adding a distinguishing value to a candidate object or
array and validates the entire witness against both schemas.

### Conservative `unknown` boundaries

leanpact never silently drops a validation-affecting keyword or approximates
semantics it cannot prove. The following always return `unknown` (exit 2):

* **Unsupported dialects and keywords** include unrecognized `$schema` URIs,
  tuple `items` in 2020-12, and 2019-09 `$recursiveRef` values other than `#`.
* **Regex features outside the verified subset**: backreferences (`\1`..`\9`),
  lookaround (`(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`), word boundaries
  (`\b`, `\B` outside `[...]`), Unicode property escapes other than
  `General_Category=Letter` / `L` (e.g. `\p{Number}`), malformed hex escapes,
  unpaired surrogates, control and unknown escapes (`\c`, `\0`..`\9`, or any non-syntax letter escape, never
  turned into literal letters), mid-pattern anchors, unescaped `{`/`}`/`]`
  outside classes, single quantifiers above `maxQuantifierRepeat = 64`, or
  nested quantifiers whose total AST size exceeds `maxRegexNodes = 1024`.
* **Unsafe `$ref` / resource limits**: external/remote `$ref` not present in the
  document or explicit `--registry` (standalone default has an empty registry
  and never fetches over the network), unresolved or ambiguous `$anchor` /
  `$dynamicAnchor`, nonproductive cyclic `$ref`/`$dynamicRef`, productive
  recursion outside the supported cases below, `$ref` crossing into a
  nested `$id` resource boundary, `$id` with a URI fragment, decimal exponents
  (positive or negative, such as `1e10001` or `1e-10001`) above
  `maxDecimalExponent = 10000` (detected before `Rat` conversion and reported as
  `unknown`, not malformed input), nesting depth above `maxSchemaDepth = 64` /
  `maxDepth = 512`, or total schema/ref node expansion above
  `maxSchemaNodes = 4096` (guarding shared-`$ref` DAGs).
* **Recursive documents** can be checked directly at a known instance depth.
  For general sources, the CLI also recognizes identical supported documents
  with guarded recursion and certain object schemas whose children reference
  the root with `{"$ref":"#"}`. For the latter,
  [`Recursive.parsedIncludes_sound`](Leanpact/Recursive.lean) proves
  inclusion by induction when both trees have the same recursive fields and
  local constraints widen. A finite search can suggest a concrete breaking
  instance, which must pass validation at its actual depth. Bounded unfolding
  never establishes general inclusion.
* General recursive, logical, `unevaluated*` and regular-expression inclusion
  can return `unknown` when neither a proof nor a counterexample is found.
  See [exact decisions and minimum witnesses](#exact-decisions-and-minimum-witnesses)
  for the domains with completeness proofs.

Semantics follow 2020-12: `integer` is any number with a zero fractional part
(`1.0` is an integer), numbers are compared exactly as rationals (no floating
point), and string length counts Unicode scalar values.

## Use the Lean library

Add the dependency to `lakefile.toml` with Lean 4.35.0, run `lake update`,
then import the part you need.

```toml
[[require]]
name = "leanpact"
git = "https://github.com/conao3/lean-leanpact"
rev = "v0.2.1"
```

| Import | Contents |
| ------ | -------- |
| `Leanpact.Core` | Verified model, validator, check, their theorems and schema constructors |
| `Leanpact` | `Leanpact.Core` and the unverified JSON, OpenAPI and command-line front ends |
| `Leanpact.Examples` | Kernel-evaluated example theorems |

`Schema.null`, `Schema.bool`, `Schema.int`, `Schema.num`, `Schema.str`,
`Schema.arr`, `Schema.obj` and `Schema.enum` build common schemas:

```lean
import Leanpact.Core
open Leanpact

def ageAtLeast (n : Rat) : Schema :=
  .obj [("age", .int (min := some n))] (required := ["age"])

#eval check (ageAtLeast 17) (ageAtLeast 18)
-- Leanpact.Verdict.incompatible (Leanpact.JVal.obj [("age", Leanpact.JVal.num 17)])

example : Compatible (ageAtLeast 18) (ageAtLeast 17) :=
  check_compatible_sound (by with_unfolding_all rfl)
```

[`Leanpact/Core.lean`](Leanpact/Core.lean) defines these constructors. Use
`Schema.mkAtom` for the remaining keywords.

## What is proved

The library models JSON values (`JVal`), regular expressions (`Regex`), and
recursive schemas (`Schema`), and defines acceptance as a plain logical
predicate, `Accepts`, written independently of `validate` and `check`. The main
theorems (in [`Leanpact/Check.lean`](Leanpact/Check.lean),
[`Leanpact/Validate.lean`](Leanpact/Validate.lean),
[`Leanpact/Subsume.lean`](Leanpact/Subsume.lean),
[`Leanpact/ScalarSubsume.lean`](Leanpact/ScalarSubsume.lean), and
[`Leanpact/Regex.lean`](Leanpact/Regex.lean)) are:

```lean
def Compatible (old new : Schema) : Prop :=
  ∀ v, Accepts old v → Accepts new v

theorem validate_iff (s : Schema) (v : JVal) :
    validate s v = true ↔ Accepts s v

theorem Accepts_jsonEq {s : Schema} {v1 v2 : JVal} (heq : JVal.jsonEq v1 v2) :
    Accepts s v1 ↔ Accepts s v2

theorem finiteEnumSubsumes_sound {a b : Schema} (h : finiteEnumSubsumes a b = true) :
    Compatible a b

theorem subsumes_sound {a b : Schema} (h : subsumes a b = true) :
    Compatible a b

theorem scalarSub_iff (a b : Scalar) :
    scalarSub a b = true ↔ ∀ v, ScalarAccepts a v → ScalarAccepts b v

theorem check_exact_compatible_iff {a b : Schema} (hex : exactDomain a b = true) :
    check a b = .compatible ↔ Compatible a b

theorem check_exact_incompatible_iff {a b : Schema} (hex : exactDomain a b = true)
    (hk : WellFormedCover a) :
    (∃ w, check a b = .incompatible w ∧ MinimalWitness a b w) ↔ ¬ Compatible a b

theorem compareSchemas_sound (old new : Schema) :
    Change.Holds old new (compareSchemas old new)

theorem Regex.matchesB_iff (r : Regex) (s : String) :
    r.matchesB s = true ↔ r.Matches s.toList

theorem Regex.subsumes_sound {r1 r2 : Regex} (h : Regex.subsumes r1 r2 = true) :
    ∀ cs, r1.Matches cs → r2.Matches cs

theorem check_compatible_sound {old new : Schema} (h : check old new = .compatible) :
    Compatible old new

theorem check_incompatible_sound {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : Accepts old w ∧ ¬ Accepts new w

theorem check_incompatible_uniqueKeys {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : w.uniqueKeys = true
```

The checker proves structural identity even for overlapping `oneOf` branches.
It can also cover an integer interval with several `anyOf` branches, split
nullable scalar types, and tighten integer bounds using `multipleOf`.
For regexes, [a bounded derivative search](Leanpact/RegexInclusion.lean)
checks a finite set of pairs of residual expressions. The certificate covers
every character interval and the empty string. Running out of search budget
provides no proof.

### Exact decisions and minimum witnesses

For the flat Lean `Scalar` model, `scalarSub_iff` covers every pair, including
a length constraint against an enumeration of strings. The
[Unicode coverage proof](Leanpact/StringCoverage.lean) bounds the lengths
worth considering before checking coverage. The model has no regex or
`multipleOf` field.

For recursive `Schema` values, [`exactDomain`](Leanpact/Minimal.lean) recognizes
two ways to decide inclusion.

* **Finite source cover.** One can enumerate every possible source value up
  to JSON equality, then validate each candidate against both schemas. This
  covers `const` and `enum` with nested arrays and objects, intersections
  with a finite conjunct, unions and exclusive choices with all branches
  finite, and conditionals with two finite branches. `WellFormedCover`
  requires unique object keys in these candidates.
* **Integer partition.** When the source forces an integer and neither side
  needs divisibility tests on integers, [the solver](Leanpact/IntegerPartition.lean)
  splits the entire integer line at rational bounds and enumerated values.
  It checks one representative closest to zero per interval. This works with
  nested Boolean combinations and conditionals, even for unbounded intervals.
  `check_integer_minimum` proves minimum absolute value.

On these domains, every returned counterexample minimizes `JVal.witnessCost`
over **all** separating instances. Count one per JSON node, add the Unicode
scalar lengths of strings and object keys, and for each reduced number p/q
add the bit length of |p| (zero for zero) and floor(log₂ q). Ties are possible.
The metric is independent of JSON formatting. The CLI checks the serialized
value again before reporting e.g. `"minimality":{"proven":true,"metric":"witnessCost","cost":5}`.
If both directions meet the exactness and key conditions,
[`compareSchemas_exact`](Leanpact/Compare.lean) rules out both partial results.

Outside these domains, bounded search tries boundary values, conditional
properties and regex derivatives. It shrinks witnesses by deleting fields,
array elements and characters and reducing numeric magnitudes. Witnesses
still pass validation and a JSON round trip. Without a `minimality` field
there is no guarantee of a global minimum.

### Lean library migration note (`FlatSchema` shim)

To support recursive schemas, composition, conditionals, and regular
expressions, `Schema` is an `inductive` type rather than the earlier flat
`structure`. Existing Lean code that constructed flat schemas with record
syntax `{ base := ..., props := [...], required := [...], additional := ... }`
can migrate by annotating the value as `FlatSchema` (which preserves the exact
old field names and `propSchema` accessor and coerces automatically to `Schema`
via `Coe FlatSchema Schema`), or by using `Schema.mkAtom`.

[`Leanpact/Examples.lean`](Leanpact/Examples.lean) has the Lean kernel run
`check` on concrete schemas, for example:

```lean
theorem age_17_to_18 :
    check (ageSchema 17) (ageSchema 18) = .incompatible (.obj [("age", .num 17)])
theorem age_18_to_17_compatible : Compatible (ageSchema 18) (ageSchema 17)
```

`make audit-axioms` checks via [`scripts/check_theorems.py`](scripts/check_theorems.py)
that every public theorem is listed in [`Audit.lean`](Audit.lean) (151 audited
theorems), that `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound` (snapshot in [`audit.expected`](audit.expected)), and runs
[leankeel](https://github.com/conao3/rust-leankeel) to reject `sorry`, custom
axioms, `unsafe`, `extern` and `implemented_by`. All Lean sources are also
searched for `sorry`, `admit`, `native_decide`, `bv_decide` and `axiom`.

## Trust boundary

The theorems are about the Lean model. The following parts are outside them
and are tested instead of proved:

* **JSON parsing** uses Lean's `Lean.Json.parse`. A separate scan rejects
  duplicate object keys in schemas, instances, registries and OpenAPI
  documents as invalid input (exit 3).
* **Schema translation** ([`Leanpact/Json.lean`](Leanpact/Json.lean))
  maps a JSON Schema document (including local `$ref` resolution,
  nested `$id` resource scoping, and conservative ECMA-262 regex parsing) to
  `Schema`. Unknown keywords and unsupported regex features are never dropped
  silently.
* **Printing and round-trip verification** of counterexamples back to finite
  JSON decimals ([`Leanpact/Cli.lean`](Leanpact/Cli.lean)).
* Recognizing identical guarded recursive documents, parsing the positive
  tree grammar, localizing diagnostics, and translating OpenAPI JSON/YAML
  into schema comparisons. Lean proves the inclusion direction for each
  parsed request and response via `apiRequestCompatible` and
  `apiResponseCompatible`, and the counterexample directions via
  `apiRequestWitness` and `apiResponseWitness`. `apiResponseCases_iff` proves
  coverage of response selector pairs for HTTP codes 100–599. HTTP routing
  and serialization are outside the model.
* **The CLI** (argument handling, files, exit codes), browser and CI adapters.

To cover this boundary (run `nix develop -c make check` to inspect the live
counts for each suite), [`scripts/check_cli.py`](scripts/check_cli.py) runs
the built CLI and cross-checks it with an independent validator,
[python-jsonschema](https://github.com/python-jsonschema/jsonschema)
(`Draft202012Validator`, 4.26.0 from nixpkgs) and Node.js (ECMA-262 regex
engine, including full `0x0000..0x10FFFF` verification of
[`Leanpact/UnicodeLetter.lean`](Leanpact/UnicodeLetter.lean) against
`/\p{Letter}/u`): every counterexample must be valid under OLD and invalid
under NEW, and every `compatible` verdict is fuzzed with thousands of generated
instances across schema pairs, CLI example cases, and flag/boundary checks.
[`scripts/check_suite.py`](scripts/check_suite.py) runs all 1,190 pinned
official Draft 2020-12 cases from
[JSON-Schema-Test-Suite](https://github.com/json-schema-org/JSON-Schema-Test-Suite)
(revision `b529d5fbf5e2`, vendored in `tests/official-suite/` with each group's
pinned `externalSchemas` passed via offline `--registry`) in both subsumption
mode (`leanpact check` with each test instance as a singleton `const` source) and direct translator+validator mode
(`leanpact validate`), enforcing exact suite size, counterexample validity,
and zero `check` vs `validate` mismatches: **1,190 / 1,190** decisive passes,
**0** `unknown_unsupported`, **0** `unknown_subsumption`, and **0** wrong
answers or errors in both modes.
[`scripts/check_changes.py`](scripts/check_changes.py) separately checks
directional application comparisons, including changes to open and closed objects,
recursive fields, conditionals, numeric bounds and regular expressions.
The [integer](scripts/check_integer.py), [minimum](scripts/check_minimal.py)
and [bidirectional](scripts/check_diff.py) suites cross-check actual CLI
results against independent validation and minimum-cost calculations.
[`Tests.lean`](Tests.lean) adds unit parser, semantics, and verdict cases
(157 cases plus registry, depth and constructor checks), including boundary, ECMA-262 regex,
Unicode `\p{Letter}`, `$id`/`$ref`/`$anchor`/`$dynamicRef`/`$dynamicAnchor`,
productive vs nonproductive recursion, `unevaluated*` composition,
`Accepts_jsonEq` key-order invariance, expansion-budget, empty `enum`,
extreme-exponent, and malformed inputs.

## The name

A schema is a *pact* with every client that already sends data.
*leanpact* checks in Lean that the new schema keeps that pact: every request
accepted by the old schema is still accepted by the new one.

## Development

```sh
nix develop -c make check   # format, lake build --wfail, tests, CLI cross-check, audit
nix develop -c make audit-axioms   # leankeel and the axiom snapshot
nix develop -c make audit   # run mutation tests in a separate Lake package
nix develop -c make browser-test   # requires Chromium on PATH
nix develop -c make distribution-test   # native archive, Action and offline npm install
nix build . .#playground    # build the CLI and browser launcher
```

The library has no dependencies beyond Lean core. See [AGENTS.md](AGENTS.md)
for the layout.

## License

Apache-2.0. See [LICENSE](LICENSE).
