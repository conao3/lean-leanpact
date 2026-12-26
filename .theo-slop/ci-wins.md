# CI execution time

## One measured opportunity

Use `lake build Leanpact.Diff --wfail` as the prerequisite for engine-check
in Makefile instead of the default build. Both ci.yml's site job and
deploy.yml run site-check. The bridge imports Leanpact.Diff and runs via
lake env lean. Neither the comparison nor the site browser test calls the
native executables. Keep the full build in the check job.

| VM measurement, Lean 4.35.0 | Seconds |
| --- | ---: |
| Clean default lake build --wfail, 58 jobs | 45.370 |
| Clean targeted build in git archive of same commit, 22 jobs | 30.118 |
| node site/engine/check.mjs site/src/engine/engine.mjs after targeted build | 4.842 |
| Additional default build after targeted build | 19.593 |
| Repeat default build with warm Lake outputs | 0.141 |

The targeted build passed all 401 byte comparisons before either executable
was built. The cold build difference is **15.252 execution seconds per site
job** on this VM. This is a single local comparison excluding queue time,
Nix setup and toolchain downloads. Hosted times can vary. The 19.593 s
incremental result includes work that normally overlaps. Do not add it to
the estimate or assume a parallel job shortens the workflow critical path.

## Other checks

- All jobs across ci.yml, ci-macos.yml, deploy.yml and release.yml have
  timeouts. No workflow sets --max-jobs 1. Only ci.yml lacks concurrency.
  Grouping superseded PR runs could save remaining work on overlapping runs.
  No overlap data was available to price that saving.
- The Nix jobs install Nix without explicit persistent store caching.
  flake.nix uses the package as checks.default, so later nix build and nix
  run can reuse it within a job. make check builds a separate checkout tree
  needed by the proof checks. The separate browser step rechecks a warm
  build. No second cold build charged for that step.
- macOS already cancels superseded runs. Deploy and release serialize runs.
  Release disables Lean caches and builds per OS on separate runners.
  No measured cross-run cache hit rate or safe release saving claimed.

No workflow, action reference or trigger changes. No actions.lock update.
