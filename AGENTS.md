# Development

- `SchemaFits/Regex.lean` defines the verified regular-expression subset
  (`Regex`, `Regex.Matches`), Brzozowski derivative matcher (`matchesB_iff`),
  structural subsumption (`subsumes_sound`), and conservative ECMA-262 parser.
- `SchemaFits/Basic.lean` defines the model (`JVal`, `Scalar`, `Schema`,
  `FlatSchema`) and the specification `Accepts`. Keep `Accepts` a plain logical
  statement; do not define it in terms of `validate` or `check`.
- `SchemaFits/Validate.lean` is the executable validator and `validate_iff`.
- `SchemaFits/ScalarSubsume.lean` is the flat scalar decision procedure,
  `scalarSub_sound`, and `scalarSub_complete`. `StringCoverage.lean` handles
  finite string enumerations over Unicode scalar values.
- `SchemaFits/IntegerPartition.lean` decides Boolean integer bounds without
  divisibility tests. `Minimal.lean` proves global minima for this domain
  and finite covers. Only claim minimality after checking the emitted value.
- `SchemaFits/Compare.lean` proves both directions of a change classification.
  `Diff.lean` runs both checks from the original texts for depth specialization.
- `SchemaFits/Subsume.lean` is the recursive syntactic subsumption test and
  `subsumes_sound`.
- `SchemaFits/StructuralEq.lean` proves reflexivity for arbitrary schema trees.
  `SchemaFits/Recursive.lean` certifies inclusion for a restricted grammar of
  self-referential object schemas by induction over finite instances.
- `SchemaFits/WitnessSearch.lean` searches regex derivatives and shrinks
  candidate JSON values. Keep these proposals behind the `IsWitness` check.
- `SchemaFits/Check.lean` is `check`, the untrusted counterexample generator,
  and the main theorems `check_compatible_sound` and
  `check_incompatible_sound`.
- `SchemaFits/Examples.lean` holds kernel-evaluated examples.
- `SchemaFits/Json.lean` and `SchemaFits/Cli.lean` are the unverified front end
  (JSON Schema translation, printing, CLI outcome). Any keyword the translation
  does not understand must be reported as unsupported, never ignored, unless it
  has no validation effect in JSON Schema 2020-12.
- `SchemaFits/Explain.lean` localizes failures for display only.
  `SchemaFits/OpenApi.lean` and `SchemaFits/Yaml.lean` project API documents
  onto the verified checker. Keep requests old-to-new and responses new-to-old.
- `playground/` serves the real CLI on loopback. Run `nix develop -c make browser-test`
  with Chromium installed to exercise its desktop and mobile flows.
- `packaging/` and `action/` ship the native checker. `make distribution-test`
  exercises a local archive, an offline npm install and mocked GitHub calls.
  The manual release workflow defaults to a dry run.
- `Main.lean` is the CLI; `Tests.lean` is the `lake test` driver;
  `scripts/check_cli.py` runs the CLI against `examples/` and cross-checks it
  with python-jsonschema.

Rules:

- No `sorry`, `admit`, `native_decide` or `axiom`. Every `theorem` must be
  listed in `Audit.lean`; run `make audit-update` after adding one and review
  the `audit.expected` diff (only `propext`, `Classical.choice`, `Quot.sound`).
- Use `nix develop -c make check` for the full check and `nix fmt` for the
  flake. `nix build` checks the distributable CLI.
- Code, comments and documentation are in English.
