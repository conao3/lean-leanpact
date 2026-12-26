# Stage 2 independent review

Pinned audit `6f676601fb3ffb4d4658e88a918c4c3ad0bedb47` on source `c1c1e4fffe26b016a37860acfa495541094ac951`.

**6 survived, 0 disproved, 0 vetoed.** All four audit findings and the two measured opportunities survived. CI1 and YAML1 are local labels for the companion reports. No purge, cache or concurrency change has evidence to justify it.

Stage 1 changed only audit artifacts. Lean 4.35.0 resolved all 516 column-one Leanpact names extracted from the module sections of the snapshot, including constructors, with Leanpact and Leanpact.Examples imported. This is a name check. The two report files leave signatures, CLI, npm, Actions and web exports intact. Action comments (action/index.cjs:85-103) and site/src/Result.tsx:72-79 consume reasonCode. Rebuild and compare the Wasm engine after future diagnostic fixes.

No finding proposes shortening child sleeps. Preserve timeout and cancellation victims, browser polling and teardown deadlines. No workflow or actions.lock edit is needed.

## F1 - Unsupported keys can change the diagnostic

**Survived** in `audit.json`. `Leanpact/Json.lean:209-214,947,1201-1203`, `Leanpact/Cli.lean:180-194,214-218,235-248,294-296`, `README.md:253-262`

With old schema `true`, varying only the new key among `custom`, `limit foo` and `resource boundary` produced `unsupported-keyword`, `resource-limit` and `reference` respectively. The messages changed too. All three values were 1. Pointer escaping leaves spaces intact. The recursive fallback requires unsupported paths on both sides, so it cannot explain these results. The committed Wasm bridge reproduced them. Native check --json returned exit 2 for all three and also misclassified #/properties/budget x/custom as resource-limit.

Keep the cause separate from user-controlled paths. Preserve reference precedence for genuine mixed failures, pointer formatting and the public parser and outcome types. Cover nested property names and both diff directions.

## F2 - Regex limits lose their documented reason

**Survived** in `audit.json`. `Leanpact/Regex.lean:674-678,795-819,831-841`, `Leanpact/Json.lean:1180-1195`, `Tests.lean:463-466`, `README.md:258-260`

The README explicitly assigns quantifier and AST bounds to `resource-limit`. The valid repeat `a{64}` parses, while `a{65}` exceeds the bound before expansion. Both that limit and unsupported lookahead `(?=a)` become `none`, then the same unsupported-keyword diagnostic. Wasm also reproduced this for `patternProperties`. The existing nested repeat case checks status only. Native check exited 1 at 64 and 2 with unsupported-keyword for 65, lookahead, the nested AST case and patternProperties with a{65}.

Keep `Regex.parseEcma? : String -> Option Regex` available. Distinguish limits internally for both pattern sites. Test the boundary, nested AST limit and unsupported syntax without changing the unknown verdict.

## F3 - Auxiliary failures reduce the named pass count

**Survived** in `audit.json`. `Tests.lean:611-700`, `lakefile.toml`, `Makefile:11-12`

There are 162 named cases. Neither auxiliary group contributes to `cases.length`, but each can increment `failed`. A failing group may already print an explanation, yet the arithmetic still misstates the named count. The ten clean Stage 1 runs (median 75.1428295 ms, recomputed) cannot exercise that branch. The unmodified native driver printed 162/162. In separate scratch copies of main, replacing just one auxiliary call with pure false (constructor, then registry) gave 161/162 and exit 1 each time under lake env lean --run.

Count named failures separately. Run both auxiliary groups, retain their diagnostics and exit 1 on any failure. Preserve the passing summary.

## F4 - OpenAPI witness assertions conflate booleans and numbers

**Survived** in `audit.json`. `scripts/check_openapi.py:27-46,341,351-354`

Ran the original `check` via Python runpy with only subprocess.run mocked for exit 1 and an incompatible finding. The request from integer minimum 0 to minimum 1 accepted false for 0. Draft202012Validator rejects false under both schemas. A nested `{"x-n": false}` also passed for `{"x-n": 0}`. Wrong direction and numeric 2 failed as expected. Numeric 0.0 passed and is valid under the old schema. All 116 unmocked OpenAPI checks passed.

Compare JSON recursively with distinct boolean and numeric categories. Preserve numeric equality, direction, presence, status and exit checks. This demonstrates a test gap only. No invalid native witness was observed.

## CI1 - Build only the bridge dependencies for engine-check

**Survived** in `ci-wins.md`. `Makefile:6-8,39-49`, `lakefile.toml`, `site/engine/Bridge.lean:1`, `site/engine/check.mjs:35-41`, `.github/workflows/ci.yml:19-36`, `.github/workflows/deploy.yml:24-25`

The bridge imports Leanpact.Diff and runs through `lake env lean --run`. The site scripts consume the committed engine and site assets. Neither native executable is required. The default targets also build the library, CLI and test driver. In separate clean archives, lake build Leanpact.Diff --wfail took 29.068 s (22 jobs). Before any executable build there, node site/engine/check.mjs site/src/engine/engine.mjs passed all 401 byte comparisons. The default lake build --wfail took 41.854 s (58 jobs). The 12.786 s saving qualifies as a verified CI saving, independent of the 1.5x threshold for code optimizations.

Narrow only the engine-check prerequisite. Keep --wfail and the independent full check job. Treat the timing as local build work saved, with no guarantee for hosted duration or workflow critical path.

## YAML1 - Avoid repeated scans in wide YAML block mappings

**Survived** in `10wh.md`. `Leanpact/Yaml.lean:212-215,275,293,323,335-339`, `Leanpact/OpenApi.lean:111-129`, `scripts/check_openapi.py:177-182`

The 304082-byte fixture fits the 2 MiB limit. For 16000 distinct names, pairs.any visits 127992000 prior entries. Recomputing all 12 Stage 1 log ratios gave 7.617520x with 95% lower endpoint 7.183509x. Fixed order could bias those measurements. Rebuilt A and B with lean -c and leanc -O3 per 10wh.md using a local Std.HashSet String for B. Alternating AB and BA across 12 fresh-process pairs after warmup gave 7.722589x geometric mean and 7.153646x lower endpoint by the same log-t method. All 256096 output bytes matched. The appended duplicate failed identically on line 16006. Six small controls also matched, covering sibling scopes, quoted keys, nested duplicates, flow and compact duplicates and a mixed sequence.

Use a fresh set of decoded string keys per block, after parsing each value. Keep pair order, duplicate row and text, flow and compact handling, and Yaml.parse unchanged. Extra space is linear in distinct keys. The speed claim applies only to this stress case.

The raw independent YAML timings are in `disproof.json` as pairs of A and B nanoseconds, starting with A first.
