# Distribution

Native binaries, npm downloads, and the Action all run the same Lean checker.
Install the [CLI from npm](#cli-installation) or use the Action in CI.

## Check pull requests

Pin the reusable Action to a reviewed full commit SHA. At runtime it fetches the
versioned native archive for the runner platform (`linux-x64`, `macos-arm64`, or
`windows-x64`) from this repository's GitHub Releases and verifies its SHA-256
before execution.

- **Embedded digests (`vX.Y.Z-action` commit)**: each release tags a child
  commit of `vX.Y.Z` that differs only in `packaging/npm/checksums.json`, which
  holds the SHA-256 of all three archives. Pinning the full SHA of this commit
  fixes both the Action code and the native binaries, and replacing a release
  asset afterwards fails verification. Resolve the commit with:

  ```sh
  git ls-remote https://github.com/conao3/lean-leanpact 'refs/tags/vX.Y.Z-action^{}'
  ```

  If the command prints nothing, that release has no Action tag. Pin a reviewed
  commit and set `version` and `sha256` instead. With an Action tag, omit
  `version` or set it to the same `X.Y.Z`, because the embedded digests do not
  cover other versions.
- **Independent binary pinning (`sha256` set)**: an explicit digest takes
  precedence over the embedded one. Fetch `SHA256SUMS` out of band from release
  `vX.Y.Z`, audit or verify the target archive
  (`leanpact-vX.Y.Z-linux-x64.tar.gz`, `leanpact-vX.Y.Z-macos-arm64.tar.gz`, or
  `leanpact-vX.Y.Z-windows-x64.tar.gz`), and pass its 64-character lowercase hex
  digest via `sha256` (each runner OS/CPU target uses its own digest).
- **Release checksums (neither available)**: `master` and `vX.Y.Z` tags keep
  `checksums.json` empty (`{}`). From such a commit, the Action downloads
  `SHA256SUMS` from the same GitHub Release as the archive. This detects
  transport corruption, while the archive and its digest share the GitHub
  Release as their root of trust.

Use GitHub-hosted runners for comparisons of untrusted PRs.

Example for one file in a repository (read-only token):

```yaml
name: Contract
on: pull_request
permissions: {contents: read}
jobs:
  compare:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v7.0.1
        with:
          fetch-depth: 0
          persist-credentials: false
      - name: Materialize the base and proposed documents
        shell: bash
        env:
          BASE: ${{ github.event.pull_request.base.sha }}
          HEAD: ${{ github.event.pull_request.head.sha }}
        run: |
          set -euo pipefail
          old=$(mktemp -p "$GITHUB_WORKSPACE" old-XXXXXX)
          new=$(mktemp -p "$GITHUB_WORKSPACE" new-XXXXXX)
          git show "$BASE:contracts/api.yaml" > "$old"
          git show "$HEAD:contracts/api.yaml" > "$new"
          echo "OLD_FILE=$(basename "$old")" >> "$GITHUB_ENV"
          echo "NEW_FILE=$(basename "$new")" >> "$GITHUB_ENV"
      - uses: conao3/lean-leanpact@FULL_COMMIT_SHA # vX.Y.Z-action
        with:
          mode: openapi
          old: ${{ env.OLD_FILE }}
          new: ${{ env.NEW_FILE }}
```

Use `mode: check` for backward compatibility of two JSON Schemas or
`mode: diff` to require equivalence in both directions. In diff mode a
widening also fails the gate. Use `mode: openapi` for 3.0 and 3.1 documents. Inputs are document paths relative to
the workspace, not commands. The Action refuses external paths and limits file
size, processing time, and captured output. A failed step keeps the checker's
exit code: 1 incompatible, 2 unknown, 3 error.

`fail-on` selects the verdicts that fail the step:

| `fail-on` | incompatible | unknown | error |
| --- | --- | --- | --- |
| `unknown` (default) | fails | fails | fails |
| `incompatible` | fails | warning | fails |
| `never` | warning | warning | fails |

Invalid input and execution errors, such as a checksum mismatch, always fail.
With `never`, read the `result` output to decide in a later step.

Set `registry` to a workspace-relative JSON file that maps external URIs to
schemas, as `--registry` does in the CLI. It applies to `check` and `diff`.
`mode: openapi` rejects it.

The allowlisted result is a step output; the summary leads with a reason and pointers or the affected API operations,
followed by the checker's JSON including witnesses. Native JSON is retained verbatim (including large
integers). No source-controlled Markdown is placed outside an indented code
block in comments/summaries.

For an optional updatable comment on same-repository PRs only, set
`permissions: {contents: read, pull-requests: write}` and add `comment: 'true'`
and `token: ${{ github.token }}` to the inputs. Comments are best-effort;
forks, unavailable permission, or unreasonably long comment histories do not
change the compatibility result. Use only the workflow's GitHub token, not a
personal token. Never use pull_request_target to execute PR changes. There is
one marker per pull request; use one commenting comparison per workflow/PR.
The token is not forwarded to the native checker. No external API is used
during a local compatibility check.

## CLI installation

Install from the npm registry with Node.js 22+ and system tar:

```sh
npm install -g @conao3/leanpact
leanpact --version
```

Alternatively, run `npx @conao3/leanpact --version`. The package has no install
scripts. On first use it downloads the matching native archive from GitHub
Releases, verifies its SHA-256 against the embedded checksum and caches the CLI.

[GitHub Releases](https://github.com/conao3/lean-leanpact/releases) also
provides the following options. For offline use, transfer the verified native
archive to the target machine.

- Native: fetch the archive and SHA256SUMS from release vX.Y.Z. Verify against
  a trusted digest or the release SHA256SUMS, unpack and run `leanpact`
  (`leanpact.exe` on Windows; keep its bundled DLLs beside it). The targets
  are Ubuntu 24.04 x64, macOS arm64 and Windows x64; other CPU/OS/libc
  combinations need a source build. Do not distribute a Nix store-linked
  developer executable as the standalone release binary.
- Homebrew: the same GitHub Release includes `leanpact.rb` with version
  and per-platform archive SHA-256 values filled in. Copy this into a trusted
  tap's Formula directory and install `OWNER/TAP/leanpact`. Linux x64 and
  Apple Silicon only. No tap is created or published by the release workflow.

## Release runbook

Before the first release to npm, register a GitHub Actions Trusted Publisher
for `@conao3/leanpact` with repository `conao3/lean-leanpact`, workflow
`release.yml` and environment `npm`. Allow publishing via OIDC.

Run a patch release from `master` with:

```sh
gh workflow run release.yml --repo conao3/lean-leanpact --ref master -f version_bump=patch
```

Choose `minor` or `major` for a larger bump. By default, `dry_run=false` and
`publish_npm=true`. Append `-f dry_run=true` to validate without pushing or
publishing, or `-f publish_npm=false` for a GitHub-only release.

Runs are serialized. The workflow builds a single
version-only candidate commit and tests it with Nix, builds native artifacts
on each OS using the checked-in lean-toolchain, smoke-tests unpacked archives,
then validates SHA256SUMS, npm packing and the Homebrew formula. The archives
have stable paths, permissions and timestamps; this is not a claim of
bit-identical compiler output across different runner images or toolchains.

The tag job runs no packaged/project code: it verifies candidate ancestry,
branch tip, file set, file modes and exact version-only blob transformations
before atomically pushing master and the annotated tag. The GitHub Release job
publishes checksummed assets and generated notes. Once the native downloads
exist, the npm job uses OIDC Trusted Publishing to publish the
packed artifact with provenance and disabled lifecycle scripts. On rerun it
skips a version already present in the npm registry.

After the GitHub Release exists, the `action-tag` job also commits the digests
from `SHA256SUMS` on top of the release commit and pushes only the annotated tag
`vX.Y.Z-action`. It does not push `master` or run project code. A rerun succeeds
if the tag already holds the same digests and fails if they differ.
Only the tag, GitHub release and Action tag jobs have contents write; only npm publish has
id-token write. No workflow runs on tag pushes. Do not manufacture or publish
release assets from a local integration test. If publishing partially succeeds,
investigate before rerunning failed jobs; never replace an already published
version. Use a subsequent patch release for corrections.

Local regression check (no network or publishing):
`python3 -I scripts/check_distribution.py .lake/build/bin/leanpact`.
Requires Node, npm, tar, Python 3.11+ and the current native CLI. Optionally run
`actionlint .github/workflows/release.yml` and `ruby -c packaging/homebrew/leanpact.rb.in`.
