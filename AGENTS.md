# Development

- `SchemaFits/Regex.lean` defines the verified regular-expression subset
  (`Regex`, `Regex.Matches`), Brzozowski derivative matcher (`matchesB_iff`),
  structural subsumption (`subsumes_sound`), and conservative ECMA-262 parser.
- `SchemaFits/Basic.lean` defines the model (`JVal`, `Scalar`, `Schema`,
  `FlatSchema`) and the specification `Accepts`. Keep `Accepts` a plain logical
  statement; do not define it in terms of `validate` or `check`.
- `SchemaFits/Validate.lean` is the executable validator and `validate_iff`.
- `SchemaFits/ScalarSubsume.lean` is the flat scalar decision procedure,
  `scalarSub_sound`, and `scalarSub_complete`.
- `SchemaFits/Subsume.lean` is the recursive syntactic subsumption test and
  `subsumes_sound`.
- `SchemaFits/Check.lean` is `check`, the untrusted counterexample generator,
  and the main theorems `check_compatible_sound` and
  `check_incompatible_sound`.
- `SchemaFits/Examples.lean` holds kernel-evaluated examples.
- `SchemaFits/Json.lean` and `SchemaFits/Cli.lean` are the unverified front end
  (JSON Schema translation, printing, CLI outcome). Any keyword the translation
  does not understand must be reported as unsupported, never ignored, unless it
  has no validation effect in JSON Schema 2020-12.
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
