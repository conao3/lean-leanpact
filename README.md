<p align="center">
  <img src="docs/assets/banner.png" alt="SchemaFits: Does your new schema still accept every old request?" width="880">
</p>

<p align="center"><strong>A Lean 4 library and CLI that proves JSON Schema changes backward compatible, or hands you a request that breaks</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-schemafits/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-schemafits/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-schemafits" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="#what-is-proved"><img src="https://img.shields.io/badge/proofs-no%20sorry%20%C2%B7%20standard%20axioms-brightgreen" alt="No sorry, standard axioms only"></a>
</p>

<p align="center">
  <a href="#try-the-cli">Try the CLI</a> |
  <a href="#supported-subset">Supported subset</a> |
  <a href="#what-is-proved">What is proved</a> |
  <a href="#trust-boundary">Trust boundary</a> |
  <a href="#development">Development</a>
</p>

# Does your new schema still accept every old request?

SchemaFits compares two JSON Schemas, `old` and `new`, and answers one question:
is every JSON instance accepted by `old` also accepted by `new`?

* **compatible**: proved, for the supported subset of JSON Schema 2020-12.
* **incompatible**: you get a concrete JSON instance that `old` accepts and
  `new` rejects, such as `{"age": 17}` after raising a minimum age from 17
  to 18.
* **unknown**: a schema uses a keyword outside the supported subset, or
  neither a proof nor a counterexample was found. SchemaFits never guesses.

Both `compatible` and every returned counterexample are backed by theorems
checked by the Lean kernel, with no `sorry`, no custom axioms and no
`native_decide`.

## Try the CLI

With Nix:

```sh
nix run github:conao3/lean-schemafits -- check old.json new.json
```

From a clone (`nix run . -- ...`), with the examples in [`examples/`](examples):

```console
$ nix run . -- check examples/age-17.json examples/age-18.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"age":17}
$ echo $?
1

$ nix run . -- check examples/age-18.json examples/age-17.json
compatible: every instance accepted by the old schema is accepted by the new schema
$ echo $?
0

$ nix run . -- check examples/user-v1.json examples/user-v2-required-email.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"id":1}

$ nix run . -- check examples/user-v1.json examples/user-v2-closed.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"extra":null,"id":1}

$ nix run . -- check examples/pattern.json examples/user-v1.json
unknown: a schema uses keywords outside the supported subset
unsupported in old: #/properties/email/pattern
$ echo $?
2
```

### Output for CI

`--json` prints exactly one JSON object on stdout:

```console
$ nix run . -- check --json examples/age-17.json examples/age-18.json
{"counterexample":{"age":17},"message":"the old schema accepts this instance but the new schema rejects it","result":"incompatible"}
$ nix run . -- check --json examples/pattern.json examples/user-v1.json
{"message":"a schema uses keywords outside the supported subset","result":"unknown","unsupported":{"new":[],"old":["#/properties/email/pattern"]}}
```

| Exit | `result`       | Meaning                                                                  |
| ---- | -------------- | ------------------------------------------------------------------------ |
| 0    | `compatible`   | Proved: every instance of OLD is an instance of NEW                      |
| 1    | `incompatible` | `counterexample` is accepted by OLD and rejected by NEW                  |
| 2    | `unknown`      | Unsupported keywords (listed as JSON Pointers), or no verdict was found  |
| 3    | `error`        | Bad arguments, unreadable file, invalid JSON, or an invalid schema       |

Input errors (exit 3) are kept apart from `unknown` (exit 2), so a CI job can
fail on broken input while treating `unknown` as a warning or a failure, as it
prefers.

## Supported subset

SchemaFits reads JSON Schema 2020-12. A schema may be `true`, `false` or an
object using these keywords:

| Where                       | Keywords                                                                                   |
| --------------------------- | ------------------------------------------------------------------------------------------ |
| Root and property schemas   | `type` (string or array), `enum` and `const` (primitive values), `minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `minLength`, `maxLength`, `minItems`, `maxItems` |
| Root only (flat objects)    | `properties`, `required`, `additionalProperties` (boolean or a property-level schema)     |
| Ignored (no validation effect) | `$schema` (2020-12 only, root only), `$id`, `$anchor`, `$comment`, `$defs`, `definitions`, `title`, `description`, `default`, `examples`, `deprecated`, `readOnly`, `writeOnly`, `format` (an annotation by default in 2020-12), `content*`, and `x-*` extensions |

Everything else, for example `pattern`, `items`, `$ref`, `allOf`, `oneOf`,
`if`, `patternProperties`, `uniqueItems`, `multipleOf`, nested `properties`,
`enum` with arrays or objects, or a `$schema` other than 2020-12, is reported
as unsupported and the answer is `unknown`. Ignoring such a keyword could turn
a wrong answer into a confident one, so SchemaFits does not.

Semantics follow 2020-12: `integer` is any number with a zero fractional part
(`1.0` is an integer), numbers are compared exactly as rationals (no floating
point), and string length counts Unicode code points.

The check is sound but not complete. It may answer `unknown` on a pair that
is in fact compatible, for example `{"type":"integer","exclusiveMinimum":0}`
against `{"type":"integer","minimum":1}`, because it does not yet tighten
bounds to integers. OpenAPI documents are planned, not supported.

## What is proved

The library models JSON values (`JVal`) and normalized schemas (`Schema`), and
defines acceptance as a plain logical predicate, `Accepts`, written separately
from the checker. The theorems (in [`SchemaFits/Check.lean`](SchemaFits/Check.lean))
are:

```lean
def Compatible (old new : Schema) : Prop :=
  ∀ v, Accepts old v → Accepts new v

theorem check_compatible_sound {old new : Schema} (h : check old new = .compatible) :
    ∀ v, Accepts old v → Accepts new v

theorem check_incompatible_sound {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : Accepts old w ∧ ¬ Accepts new w

theorem check_incompatible_not_compatible {old new : Schema} {w : JVal}
    (h : check old new = .incompatible w) : ¬ Compatible old new
```

Supporting results include `validate_iff` (the executable validator agrees with
`Accepts`) and `subsumes_sound` (the syntactic subsumption test implies
`Compatible`). The counterexample search is a heuristic and is not trusted:
every candidate is re-checked with the proved validator before it is returned.

[`SchemaFits/Examples.lean`](SchemaFits/Examples.lean) has the Lean kernel run
`check` on concrete schemas, for example:

```lean
theorem age_17_to_18 :
    check (ageSchema 17) (ageSchema 18) = .incompatible (.obj [("age", .num 17)])
theorem age_18_to_17_compatible : Compatible (ageSchema 18) (ageSchema 17)
```

`make audit` checks that every theorem is listed in [`Audit.lean`](Audit.lean),
that `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound` (snapshot in [`audit.expected`](audit.expected)), and runs
[leankeel](https://github.com/conao3/rust-leankeel) to reject `sorry`, custom
axioms, `unsafe`, `extern` and `implemented_by`. The sources are also searched
for `sorry`, `admit`, `native_decide` and `axiom`.

## Trust boundary

The theorems are about the Lean model. The following parts are outside them
and are tested instead of proved:

* **JSON parsing** uses Lean's `Lean.Json.parse`. Duplicate object keys keep
  the last value.
* **Schema translation** ([`SchemaFits/Json.lean`](SchemaFits/Json.lean))
  maps a JSON Schema document to `Schema`, including combining `minimum` with
  `exclusiveMinimum`, and `enum` with `const`. Unknown keywords are never
  dropped silently.
* **Printing** a counterexample back to JSON (exact decimals).
* **The CLI** (argument handling, files, exit codes).

To cover this boundary, [`scripts/check_cli.py`](scripts/check_cli.py) runs
the built CLI and cross-checks it with an independent validator,
[python-jsonschema](https://github.com/python-jsonschema/jsonschema)
(`Draft202012Validator`, 4.26.0 from nixpkgs): every counterexample must be
valid under OLD and invalid under NEW, and every `compatible` verdict is fuzzed
with thousands of generated instances. It also checks error handling and exit
codes. [`Tests.lean`](Tests.lean) adds 33 parser and verdict cases, including
boundary and malformed inputs.

## The name

*SchemaFits* asks whether the new schema still *fits* the old data: whether
every request that fitted the old schema still fits the new one.

## Development

```sh
nix develop -c make check   # format, lake build --wfail, tests, CLI cross-check, audit
nix develop -c make audit   # leankeel and #print axioms snapshot only
nix build                   # build the CLI
```

The library has no dependencies beyond Lean core. See [AGENTS.md](AGENTS.md)
for the layout.

## License

Apache-2.0. See [LICENSE](LICENSE).
