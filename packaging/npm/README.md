# @conao3/schemafits

Run `npx --yes @conao3/schemafits@X.Y.Z check OLD.json NEW.json` or use the
`openapi` subcommand. Replace X.Y.Z with a published release. The package
executes the official native CLI, not a JavaScript implementation. It downloads
the matching SHA-256-verified GitHub Release archive on first use and caches it
under your user cache directory. Requires Node 22+ and tar. Linux x64, Apple
Silicon and Windows x64 have release targets. No install hook or dependencies.

Source, license and trust boundary: https://github.com/conao3/lean-schemafits
