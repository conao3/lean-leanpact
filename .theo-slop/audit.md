# Stage 1 evidence for Leanpact 0.2.1

The native driver passed 162 named cases in each of ten runs. The median was
75.14 ms. Each process also ran nine registry or instance scenarios and nine
constructor comparisons. See baseline.json for the counts and raw times.

| ID | Finding | Evidence |
| --- | --- | --- |
| F1 | An unsupported key can change the reported reason to a reference failure or a resource limit. | Three native checks varying only the key |
| F2 | A repeat count above 64 loses the documented resource-limit reason. | Native comparison with unsupported lookahead |
| F3 | An auxiliary test failure lowers the reported named-case pass count. | Static trace of the driver failure path |
| F4 | The OpenAPI witness assertion accepts false for expected zero. | Mocked process output passed the real assertion |

F1 and F2 affect diagnostics. All probes retained exit 2. F4 concerns the
test oracle. The mock makes no claim that the native checker emitted false.
See audit.json for exact inputs, locations and independent verification steps.

## Purge review

- No exact duplicate among 162 named case bodies after removing names and
  normalizing whitespace. The 5000-level instance hits the raw 512-level
  limit. The 500-level case reaches the separate value conversion limit of
  64. Keep both. The weak assertion in F4 still checks direction and presence.
- No private declaration established as dead. The fallback annotation list
  includes definition containers handled earlier by the parser, but the
  list itself is public. No removal recommended.
- The browser waits poll state or download completion with deadlines.
  No unnecessary fixed sleep identified. Victim processes excluded.

No purge or implementation changes. The API snapshot covers Lean, the CLI,
report fields, the web bridge and both Actions. See ci-wins.md for one site
build saving and 10wh.md for one qualifying parser experiment. All findings
remain subject to independent review.
