# leanpact Compatibility Lab

![The compatibility lab comparing two JSON Schemas and showing a verified breaking witness](../playground/preview.png)

The editors send the two source texts to the compiled Lean CLI. Pick a mode.

* **Compatibility** asks whether every old value still fits. Use **Smallest
  counterexample** to see a [proved minimum](../README.md#exact-decisions-and-minimum-witnesses).
* **Both directions** classifies the change. For the overlapping ranges, the
  left-to-right comparison loses `10` and the reverse comparison finds the
  newly accepted `21`.
* **OpenAPI** checks requests and responses in opposite directions and shows
  findings by operation. Try the [3.0 to 3.1 migration](openapi.md).

Use **Load file** on either side. Switching modes keeps separate drafts in
memory until you reload the page. **Save JSON** downloads the original CLI
report, preserving `null` witnesses and numbers beyond JavaScript’s safe
integer range. A timeout produces a transport error.

## Run locally

With Nix, run `nix run github:conao3/lean-leanpact#playground`.
From this checkout use `nix run .#playground`.

With Python 3.10+ on Linux/macOS (or Linux under WSL) and a trusted native
`leanpact` executable:

```sh
python3 playground/server.py --bin .lake/build/bin/leanpact --port 8765
```

Open <http://127.0.0.1:8765/>. The first check shows why adding an **optional**
typed property can break compatibility: a previously accepted object can
already have a different type at that property. Try the age preset, then swap
the two inputs. A proved widening, a breaking witness, unsupported input, and
a transport failure are distinct outcomes. An unsupported pattern preset
illustrates the difference between “unknown” and “incompatible.”

Checks run after a short pause in editing; uncheck **Live checks** for manual
mode. Use **Run check** or Ctrl/Command+Enter. **Clear result** leaves the
documents intact. **Copy witness** copies JSON; if clipboard access is denied
the text is selected for ordinary copy. The layout stacks on small screens,
all controls are keyboard accessible, and verdicts are announced to screen
readers. Schemas are not persisted, sent to analytics, or placed in URLs.

## Serve it for visitors with no installation

This is a same-origin web application, not a static-only viewer. Visitors need
only a browser; an operator must run the backend. Put the three local assets
and server from `playground/` on a Linux host with Python and the native binary. Ready-to-adapt [systemd and Caddy templates](../playground/deploy/) are included; adjust all paths and origins before use.
Run the application as an unprivileged service, with the filesystem read-only
except for a small private temporary directory, then place an HTTPS reverse
proxy **on the same host**. Example configuration (replace the example domain;
no service is deployed by this repository):

```sh
python3 playground/server.py --bin /opt/leanpact/leanpact --port 8765 \
  --public-origin https://schemas.example.org
```

```caddyfile
schemas.example.org {
    request_body {
        max_size 64KB
    }
    reverse_proxy 127.0.0.1:8765 {
        header_up Host {http.request.host}
    }
}
```

Keep the original public Host header so Host and browser Origin match; do not
configure wildcard origins. No option enables binding to all interfaces.
Configure TLS, connection/read timeouts, client rate limits, and a container
or service memory/CPU quota at the infrastructure boundary. The worker does
not require outbound network; deny egress at that boundary for public
deployment. Supply a private writable `TMPDIR`. Do not run with credentials or
mount private repositories into the service. The process limits are defensive
bounds, **not** a privilege sandbox. Do not log request bodies at the proxy.
A server operator can see submissions just like any other HTTP service; use
the local version for private schemas. Static hosting alone, including GitHub
Pages, cannot execute this native-CLI backend directly. For a separate
zero-install browser demo that runs the Lean checker compiled to WebAssembly
inside a Web Worker (with no Python backend), visit
<https://sample.conao3.com/leanpact/>.

## Transport and limits

Send a `POST` to `/api/check`, `/api/diff` or `/api/openapi` with
`Content-Type: application/json` and exactly two strings, for example
`{"old":"true","new":"false"}`. Each string contains JSON source text.
The OpenAPI endpoint also accepts the [supported YAML subset](openapi.md).
The server chooses a fixed command from the route and supplies the two
private files to the CLI with `--json`. The four CLI verdicts (including invalid
schema) are forwarded as JSON over HTTP 200. Transport failures use non-200 and
an `error` field. The frontend reads `diagnostic.reason`, schema/instance
pointers, and expected/actual when present; it also works with older releases
that supply only a message, unsupported keywords or witness.

Only three literal asset routes are served, with restrictive CSP and no CORS.
Request body: 64 KiB; each UTF-8 schema: 24 KiB; stdout: 128 KiB. At most 24
connections and two verifiers run at once. Checks are limited to three CPU
seconds, five seconds elapsed, and 4 GiB of virtual address space per worker.
The native runtime reserves address space for worker threads; limit physical
memory at the service boundary. A 12-second request deadline and 80 KiB
combined header/body budget bound slow inputs. As with other failures, a resource-limit hit is a service error, not
proof of incompatibility. No filesystem or network reference resolver is
exposed. The local server checks Host, Origin and cross-site fetch metadata.

## Verify

```sh
python3 scripts/check_playground.py .lake/build/bin/leanpact
node playground/test-browser.mjs .lake/build/bin/leanpact
# Optional: regenerate the real desktop screenshot with the browser suite
node playground/test-browser.mjs .lake/build/bin/leanpact playground/preview.png
```

The transport suite uses only the Python standard library and the actual CLI.
The second suite needs Node.js and a local Chromium executable (override
`CHROMIUM` if needed). It starts private loopback HTTP and drives Chromium via
a debugging pipe, not an exposed debugging port. It checks the actual
counterexample, swap, copy, clear, precision, unknown vs. compatible, keyboard
run and a 375-pixel mobile layout. Set `TMPDIR` to place temporary files under
a directory of your choice; never use it for permanent application data.
