# SchemaFits Compatibility Lab

![The compatibility lab comparing two JSON Schemas and showing a verified breaking witness](../playground/preview.png)

The question is directional: **does every old value fit the new schema?** The
editors submit the two source strings to the compiled Lean CLI. The page does
not implement validation, synthesize witnesses in JavaScript, or turn a timeout
into a verdict. An incompatible result includes the actual CLI witness. Its
numeric tokens remain exact even above JavaScript's safe integer range.

## Run locally

With Nix, run `nix run github:conao3/lean-schemafits#playground`.
From this checkout use `nix run .#playground`.

With Python 3.10+ on Linux/macOS (or Linux under WSL) and a trusted native
`schemafits` executable:

```sh
python3 playground/server.py --bin .lake/build/bin/schemafits --port 8765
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
python3 playground/server.py --bin /opt/schemafits/schemafits --port 8765 \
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
Pages, cannot execute the native checker. There is no simulated browser-only
fallback or prepublished endpoint.

## Transport and limits

`POST /api/check` with `Content-Type: application/json` and a JSON object with
exactly two **strings**: `{"old":"{\"type\":\"integer\"}","new":"true"}`.
These are JSON source text, not filenames, registry URLs, flags, or already
converted JS numeric values. The server creates private files and runs
`schemafits check --json old.json new.json` as an argument vector, never via a
client-supplied command or shell. The four CLI verdicts (including invalid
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
python3 scripts/check_playground.py .lake/build/bin/schemafits
node playground/test-browser.mjs .lake/build/bin/schemafits
# Optional: regenerate the real desktop screenshot with the browser suite
node playground/test-browser.mjs .lake/build/bin/schemafits playground/preview.png
```

The transport suite uses only the Python standard library and the actual CLI.
The second suite needs Node.js and a local Chromium executable (override
`CHROMIUM` if needed). It starts private loopback HTTP and drives Chromium via
a debugging pipe, not an exposed debugging port. It checks the actual
counterexample, swap, copy, clear, precision, unknown vs. compatible, keyboard
run and a 375-pixel mobile layout. Set `TMPDIR` to place temporary files under
a directory of your choice; never use it for permanent application data.
