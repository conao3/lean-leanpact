# JSON Schema Diff page

The English and Japanese page for `https://s.conao3.com/tools/json-schema-diff/`.
It runs the leanpact comparison in the browser, so schemas are not uploaded.

- `src/copy.ts` holds the text in both languages, and `src/seo.ts` holds the URLs
  and search metadata. `vp build` writes complete HTML for each language and the
  sitemap.
- `src/engine/` is the committed WebAssembly build of `../Leanpact` and
  `engine/Bridge.lean`. After changing the Lean sources, run
  `nix develop .#wasm -c bash site/engine/build.sh` from the repository root.
  `make engine-check` compares the committed engine with native Lean.

## Checks

```sh
nix develop -c make site-check         # engine, format, lint, types, tests, build
nix develop -c make site-browser-test  # needs Chromium
```

To test the real routing, serve `dist/` with `wrangler dev` 4.148 or later and set
`SITE_ORIGIN` for `scripts/test-browser.mjs`. Earlier versions ignore
`assets.base_path`.

## Deployment

`wrangler.toml` defines a Worker with static assets only. Its routes cover
`/tools/json-schema-diff` on `s.conao3.com`. The Worker for the rest of that host is
built and deployed from another repository, and neither build reads the other's files.

The manual `Deploy` workflow runs the checks and pushes `master` to the `deploy`
branch. Workers Builds must watch that branch with these settings:

| Setting           | Value                        |
| ----------------- | ---------------------------- |
| Worker name       | `json-schema-diff`           |
| Production branch | `deploy` (no preview builds) |
| Root directory    | `/site`                      |
| Build command     | `pnpm run build`             |
| Deploy command    | `npx wrangler deploy`        |
