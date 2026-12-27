# leanpact CLI, Schema Gate & CI Reference

## Installation

Install from npm (Node.js 22+ and `tar` on `linux-x64`, `darwin-arm64`, `win32-x64`):

```sh
npm install -g @conao3/leanpact
leanpact check old.json new.json
```

Or run with Nix:

```sh
nix run github:conao3/lean-leanpact -- check old.json new.json
```

See [distribution.md](distribution.md#cli-installation) for offline archives, SHA256SUMS, and Homebrew.

## Commands

```console
$ leanpact check [--json] [--registry FILE] OLD.json NEW.json
$ leanpact validate [--json] [--registry FILE] SCHEMA.json INSTANCE.json
$ leanpact diff [--json] [--registry FILE] OLD.json NEW.json
$ leanpact openapi [--json] OLD.yaml NEW.json
$ leanpact gate --json --verify-cmd 'python3 examples/decode_new.py' OLD.json NEW.json
```

- `--registry FILE`: Offline URI-to-schema JSON map (`{ "https://...": <schema>, ... }`). No network fetch ever occurs.
- `check` allows widening (`old` subset of `new`). `diff` checks both directions (`forward`, `reverse`, `change`).
- `openapi` checks OpenAPI 3.0 and 3.1 contracts (requests must widen or stay the same; responses must narrow or stay the same). See [openapi.md](openapi.md).

### `diff` Changes & Exit Codes

| Change | Meaning | Exit |
| --- | --- | --- |
| `equivalent` | Both inclusions proved | 0 |
| `widened` / `narrowed` | Strict inclusion proved, with a witness in the other direction | 1 |
| `incomparable` | One value gained and another lost | 1 |
| `different` | A witness proves a change while one direction remains open | 1 |
| `unknown` | Neither a change nor equivalence established | 2 |
| `error` | Invalid input | 3 |

## JSON Output & Exit Codes

`--json` prints one JSON object to stdout with RFC 6901 `diagnostic.schemaPointer` and `diagnostic.instancePointer`:

```console
$ leanpact check --json examples/age-17.json examples/age-18.json | jq .
{
  "counterexample": { "age": 17 },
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

| Exit | JSON `result` | `check OLD NEW` meaning | `validate SCHEMA INSTANCE` meaning |
| ---- | -------------- | --- | --- |
| 0 | `compatible` | Proved: every instance of OLD is accepted by NEW | Valid: INSTANCE is accepted by SCHEMA |
| 1 | `incompatible` | `counterexample` is accepted by OLD and rejected by NEW | Invalid: INSTANCE is rejected by SCHEMA |
| 2 | `unknown` | Unsupported keywords (JSON Pointers), resource limit, or no verdict | Unsupported keywords or resource limit |
| 3 | `error` | Bad arguments, unreadable file, invalid JSON, or invalid schema | Bad arguments, unreadable file, invalid JSON, or invalid schema |

### `unknown` Reason Codes

| `reasonCode` | Meaning |
| ------------ | ------- |
| `unsupported-keyword` | Keyword, `$schema` dialect, or regex feature outside the verified subset (`unsupported.old` / `unsupported.new`) |
| `reference` | Unresolved offline `$ref`/`$dynamicRef`/`$anchor`, nested `$id` boundary crossing, or unestablished recursion |
| `resource-limit` | Exceeded defensive bound (exponent, nesting depth, regex AST/quantifier bound, or total schema node budget) |
| `witness-serialization` | Candidate counterexample failed round-trip JSON printing, re-parsing, and re-validation |
| `inconclusive` | Both schemas translated into the model, but bounded search neither proved inclusion nor found a witness |

## Schema Gate & Composite GitHub Action

`gate` runs the same inclusion proof and witness checks as `check`, and optionally replays any counterexample against a trusted decoder via `--verify-cmd` (stdin: one JSON value + newline + EOF; exit `0` = `accepted`, exit `1` = `rejected`, other = `error` with gate exit `3`).

Use [`actions/schema-gate`](../actions/schema-gate/action.yml) in GitHub Actions:

```yaml
- run: lake build leanpact
- uses: ./actions/schema-gate
  with:
    leanpact: .lake/build/bin/leanpact
    old: examples/user-v1.json
    new: examples/user-v2-required-email.json
    verify-cmd: python3 examples/decode_new.py
```

External repositories reference `conao3/lean-leanpact/actions/schema-gate@<commit-sha>`. The action writes a Markdown job summary, outputs `summary`, `result`, and `artifact-id`, and uploads `counterexample.json` as `leanpact-counterexample` when a witness exists.
