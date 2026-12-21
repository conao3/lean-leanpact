# @conao3/leanpact

Install from the npm registry with `npm install -g @conao3/leanpact`, then run
`leanpact check OLD.json NEW.json` or `leanpact openapi OLD.yaml NEW.yaml`.
To try the CLI without a global install, run `npx @conao3/leanpact --version`.

The package runs the official native CLI. It downloads
the matching SHA-256-verified GitHub Release archive on first use and caches it
under your user cache directory. Requires Node 22+ and tar. Linux x64, Apple
Silicon and Windows x64 have release targets. No install hook or dependencies.

Source, license and trust boundary: https://github.com/conao3/lean-leanpact
