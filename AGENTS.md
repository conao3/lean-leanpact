# Development

- `Leanpact/Regex.lean` defines the verified regular-expression subset
  (`Regex`, `Regex.Matches`), Brzozowski derivative matcher (`matchesB_iff`),
  structural subsumption (`subsumes_sound`), and conservative ECMA-262 parser.
- `Leanpact/Basic.lean` defines the model (`JVal`, `Scalar`, `Schema`,
  `FlatSchema`) and the specification `Accepts`. Keep `Accepts` a plain logical
  statement; do not define it in terms of `validate` or `check`.
- `Leanpact/Validate.lean` is the executable validator and `validate_iff`.
- `Leanpact/ScalarSubsume.lean` is the flat scalar decision procedure,
  `scalarSub_sound`, and `scalarSub_complete`. `StringCoverage.lean` handles
  finite string enumerations over Unicode scalar values.
- `Leanpact/IntegerPartition.lean` decides Boolean integer bounds without
  divisibility tests. `Minimal.lean` proves global minima for this domain
  and finite covers. Only claim minimality after checking the emitted value.
- `Leanpact/Compare.lean` proves both directions of a change classification.
  `Diff.lean` runs both checks from the original texts for depth specialization.
- `Leanpact/Subsume.lean` is the recursive syntactic subsumption test and
  `subsumes_sound`.
- `Leanpact/StructuralEq.lean` proves reflexivity for arbitrary schema trees.
  `Leanpact/Recursive.lean` certifies inclusion for a restricted grammar of
  self-referential object schemas by induction over finite instances.
- `Leanpact/WitnessSearch.lean` searches regex derivatives and shrinks
  candidate JSON values. Keep these proposals behind the `IsWitness` check.
- `Leanpact/Check.lean` is `check`, the untrusted counterexample generator,
  and the main theorems `check_compatible_sound` and
  `check_incompatible_sound`.
- `Leanpact/Core.lean` is the public entry point for the verified modules and
  defines the schema constructors. It must not import a front end.
  `Leanpact.lean` adds the front ends.
- `Leanpact/Examples.lean` holds kernel-evaluated examples. Only `Tests.lean` and
  `Audit.lean` import it.
- `Leanpact/Json.lean` and `Leanpact/Cli.lean` are the unverified front end
  (JSON Schema translation, printing, CLI outcome). Any keyword the translation
  does not understand must be reported as unsupported, never ignored, unless it
  has no validation effect in JSON Schema 2020-12.
- `Leanpact/Explain.lean` localizes failures for display only.
  `Leanpact/OpenApi.lean` and `Leanpact/Yaml.lean` project API documents
  onto the verified checker. Keep requests old-to-new and responses new-to-old.
- `playground/` serves the real CLI on loopback. Run `nix develop -c make browser-test`
  with Chromium installed to exercise its desktop and mobile flows.
- `site/` is the public page for `https://s.conao3.com/tools/json-schema-diff/`.
  See [its README](site/README.md). After changing `Leanpact/`, rebuild its Wasm
  engine and run `nix develop -c make site-check site-browser-test`.
- `packaging/` and `action/` ship the native checker. `make distribution-test`
  exercises a local archive, an offline npm install and mocked GitHub calls.
  For an approved patch release, run
  `gh workflow run release.yml --repo conao3/lean-leanpact --ref master -f version_bump=patch`.
  This publishes GitHub assets, tags `vX.Y.Z-action` with embedded digests and
  uses OIDC Trusted Publishing in the `npm` environment by default. Append `-f dry_run=true` for validation only.
  See the [release runbook](docs/distribution.md#release-runbook).
- `Main.lean` is the CLI; `Tests.lean` is the `lake test` driver;
  `scripts/check_cli.py` runs the CLI against `examples/` and cross-checks it
  with python-jsonschema.

Rules:

- No `sorry`, `admit`, `native_decide`, `bv_decide` or `axiom`. Every public
  `theorem` must be listed in `Audit.lean`; run `make audit-update` after adding
  one and review the `audit.expected` diff (only `propext`, `Classical.choice`,
  `Quot.sound`).
- Use `nix develop -c make check` for the full check and `nix fmt` for the
  flake. `nix build` checks the distributable CLI.
- Code, comments and documentation are in English.

## Proof checks

- The Lean library has no external Lake dependencies. Use the toolchain in
  `lean-toolchain` for both packages. `lake test` runs `leanpact_test`.
- `make check` runs `make audit-axioms` on the normal build. This checks
  leankeel's six deny rules and the public theorem snapshot. Include every
  new public theorem in `Audit.lean`.
- Run `nix develop -c make audit` separately after changes to the logic.
  The pinned leanassay dependency lives only in `audit/`. The audit checks
  optional lower and upper lengths against `LenOk`, numeric bound validators and
  subsumption (`lowerB`, `upperB`, `lowerSub`, `upperSub`) against `LowerOk` and
  `UpperOk`, bilateral change classification (`classifyChange`), and OpenAPI
  response dispatch against the first declared key in exact, class, default
  order (including unrelated distractor keys). A mutation run samples
  implementations, so its verdicts do not establish correctness of the entire
  checker.
- Axioms and theorems about recursive schema languages are checked by Lean.
  The full inclusion relation quantifies over arbitrary JSON values and
  cannot be evaluated as a Boolean mutation oracle. Keep the CLI differential
  tests and the official suite for input conversion, the parsers, and output.
