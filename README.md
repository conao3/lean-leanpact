<p align="center">
  <img src="docs/assets/banner.png" alt="leanpact: Prove JSON Schema compatibility in Lean 4 or get a counterexample" width="880">
</p>

<p align="center"><strong>A Lean 4 library and CLI that proves JSON Schema changes backward compatible, or hands you a request that breaks</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanpact/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanpact/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leanpact" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.37.1-blue" alt="Lean v4.37.1"></a>
</p>

<p align="center">
  <a href="https://sample.conao3.com/leanpact/">Live demo</a> |
  <a href="#quick-start">Quick start</a> |
  <a href="#key-capabilities">Capabilities</a> |
  <a href="#documentation">Docs</a> |
  <a href="docs/openapi.md">OpenAPI</a> |
  <a href="docs/distribution.md">Packages</a> |
  <a href="#development">Development</a>
</p>

# leanpact

Tightening a bound or adding an optional typed field in JSON Schema can silently break clients that already send valid JSON. `leanpact` compares `old` and `new` schemas in Lean 4 and either proves that every instance accepted by `old` is still accepted by `new`, or returns a concrete JSON counterexample with exact RFC 6901 pointers.

## Quick start

Run with npm (`Node.js 22+` on `linux-x64`, `darwin-arm64`, `win32-x64`) or Nix (`nix run github:conao3/lean-leanpact -- check old.json new.json`):

```console
$ npx @conao3/leanpact check examples/age-17.json examples/age-18.json
incompatible: the old schema accepts this instance but the new schema rejects it
counterexample: {"age":17}
reason: number is below the inclusive minimum (new #/properties/age/minimum, instance #/age); expected: 18; actual: 17

$ npx @conao3/leanpact check examples/age-18.json examples/age-17.json
compatible: every instance accepted by the old schema is accepted by the new schema
```

Every comparison returns one of three verdicts:

- **compatible** (exit `0`): proved for the supported JSON Schema subset.
- **incompatible** (exit `1`): concrete JSON counterexample accepted by `old` and rejected by `new` (for example, adding an optional string `nickname` to an open object breaks an existing client sending `{"nickname":null}`).
- **unknown** (exit `2`): unsupported keyword or inconclusive search; `leanpact` never guesses.

[![Compare two editable schemas and inspect a breaking request](playground/preview.png)](docs/playground.md)

Try the WebAssembly playground in your browser at [sample.conao3.com/leanpact](https://sample.conao3.com/leanpact/) or run locally with `nix run github:conao3/lean-leanpact#playground`.

## Key capabilities

- **Multi-draft JSON Schema support**: Draft 2020-12, Draft 2019-09, and Draft-07 (including `$ref`/`$id`/`$dynamicRef`, `unevaluated*`, conditionals, exact rational numbers, and verified ECMA-262 regex), passing **1,190 / 1,190** official Draft 2020-12 test suite cases with 0 mismatches.
- **Bidirectional `diff` & OpenAPI 3.0/3.1**: Run `leanpact diff` to classify `equivalent`, `widened`, `narrowed`, or `incomparable`, or `leanpact openapi` to check request widening and response narrowing per operation.
- **CI schema gate & decoder replay**: `leanpact gate --verify-cmd` replays counterexamples against your real decoder, backed by a Composite GitHub Action (`actions/schema-gate`) and `--json` diagnostics.
- **151 audited Lean theorems**: Core soundness, `validate_iff`, and global minimum-cost witnesses (`witnessCost`) are proved in Lean 4 with zero dependencies beyond Lean core, also usable directly as a Lake library (`Leanpact.Core`).

## Documentation

- [CLI, schema gate & CI reference](docs/cli-and-ci.md): All subcommands (`check`, `validate`, `diff`, `openapi`, `gate`), `--json` schema, exit codes, `reasonCode`, and Composite GitHub Action.
- [Specification, proofs & trust boundary](docs/specification.md): Full keyword matrix, conservative `unknown` boundaries, Lean library API, theorem listings, and test suite verification.
- [Playground](docs/playground.md) | [OpenAPI checks](docs/openapi.md) | [GitHub Action, npm & Homebrew packages](docs/distribution.md)

## Development

```sh
nix develop -c make check            # format, lake build --wfail, tests, CLI cross-check, audit
nix develop -c make audit-axioms     # leankeel and axiom snapshot
nix develop -c make audit            # leanassay mutation audit
nix build . .#playground             # build CLI and local playground
```

## License

[Apache-2.0](LICENSE)
