#!/usr/bin/env python3
"""Serve the bundled SchemaFits lab and run the native checker on bounded inputs."""
import argparse
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
ROUTES = {"/": ("index.html", "text/html; charset=utf-8"),
          "/lab.css": ("lab.css", "text/css; charset=utf-8"),
          "/lab.js": ("lab.js", "text/javascript; charset=utf-8")}
BODY_LIMIT, SCHEMA_LIMIT, OUTPUT_LIMIT = 64 * 1024, 24 * 1024, 128 * 1024
TIMEOUT = 5
CODES = ["compatible", "incompatible", "unknown", "error"]


COMMANDS = {"/api/check": "check", "/api/diff": "diff", "/api/openapi": "openapi"}


def worker(binary, mode):
    if mode not in COMMANDS.values():
        raise SystemExit("Unknown command")
    # A fresh single-threaded process applies limits before exec; no threaded preexec_fn.
    import resource
    for cap, value in [(resource.RLIMIT_CPU, 3), (resource.RLIMIT_AS, 4 * 1024**3),
                       (resource.RLIMIT_FSIZE, OUTPUT_LIMIT), (resource.RLIMIT_CORE, 0)]:
        prior = resource.getrlimit(cap)[1]
        bound = value if prior == resource.RLIM_INFINITY else min(prior, value)
        resource.setrlimit(cap, (bound, bound))
    os.execve(binary, [binary, mode, "--json", "old.json", "new.json"],
              {"LANG": "C.UTF-8", "LEAN_NUM_THREADS": "1"})


class Problem(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


def check(binary, mode, old, new):
    with tempfile.TemporaryDirectory(prefix="schemafits-") as tmp:
        root = Path(tmp)
        for filename, src in [("old.json", old), ("new.json", new)]:
            (root / filename).write_bytes(src)
        with (root / "out").open("w+b") as out:
            try:
                proc = subprocess.run([sys.executable, "-I", "-B", str(HERE / "server.py"),
                                       "--worker", str(binary), mode], cwd=root,
                                      stdin=subprocess.DEVNULL, stdout=out,
                                      stderr=subprocess.DEVNULL, timeout=TIMEOUT, check=False)
            except subprocess.TimeoutExpired as exc:
                raise Problem(503, "The verifier reached its time limit. Try smaller schemas.") from exc
            out.seek(0)
            result = out.read(OUTPUT_LIMIT + 1)
        if len(result) > OUTPUT_LIMIT or proc.returncode not in range(4):
            raise Problem(503, "The verifier could not finish within its resource limits.")
        try:
            obj = json.loads(result, parse_int=str, parse_float=str)
            if not isinstance(obj, dict) or obj.get("result") != CODES[proc.returncode]:
                raise ValueError()
        except (ValueError, RecursionError) as exc:
            raise Problem(502, "The verifier did not return a complete result.") from exc
        return result  # Do not re-encode numbers or change the CLI's counterexample.


class Server(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 16

    def __init__(self, port, binary, public_origin=None):
        super().__init__(("127.0.0.1", port), Handler)
        self.binary = binary
        self.slots = threading.BoundedSemaphore(24)
        self.jobs = threading.BoundedSemaphore(2)
        p = self.server_address[1]
        self.origins = {f"127.0.0.1:{p}": f"http://127.0.0.1:{p}",
                        f"localhost:{p}": f"http://localhost:{p}"}
        if public_origin:
            self.origins[urlsplit(public_origin).netloc] = public_origin

    def process_request(self, request, address):
        if not self.slots.acquire(blocking=False):
            self.shutdown_request(request)
            return
        try:
            request.settimeout(5)
            super().process_request(request, address)
        except BaseException:
            self.slots.release()
            raise

    def process_request_thread(self, request, address):
        try:
            super().process_request_thread(request, address)
        finally:
            self.slots.release()


class BudgetReader:
    def __init__(self, raw):
        self.raw = raw
        self.remaining = BODY_LIMIT + 16 * 1024

    def take(self, method, size):
        if self.remaining <= 0:
            raise ConnectionError("request read budget exhausted")
        n = min(self.remaining, size) if size >= 0 else self.remaining
        data = method(n)
        self.remaining -= len(data)
        return data

    def readline(self, size=-1):
        return self.take(self.raw.readline, size)

    def read(self, size=-1):
        return self.take(self.raw.read, size)

    def close(self):
        self.raw.close()


class Handler(BaseHTTPRequestHandler):
    def setup(self):
        super().setup()
        self.rfile = BudgetReader(self.rfile)
        self.deadline = threading.Timer(12, self.expire)
        self.deadline.daemon = True
        self.deadline.start()

    def expire(self):
        try:
            self.connection.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass

    def finish(self):
        self.deadline.cancel()
        super().finish()

    server_version = "SchemaFits"
    sys_version = ""

    def log_message(self, *args):
        pass  # Do not collect submitted schemas, paths, or per-request analytics.

    def send_body(self, status, data, mime="application/json"):
        self.send_response(status)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy", "default-src 'none'; script-src 'self'; "
                         "style-src 'self'; img-src 'self'; connect-src 'self'; "
                         "frame-ancestors 'none'; base-uri 'none'; form-action 'none'")
        self.end_headers()
        self.wfile.write(data)

    def fail(self, status, message):
        self.send_body(status, json.dumps({"error": message}).encode())

    def origin_ok(self):
        hosts = self.headers.get_all("Host", [])
        origins = self.headers.get_all("Origin", [])
        match = self.server.origins.get(hosts[0]) if len(hosts) == 1 else None
        return match and (not origins or origins == [match]) and (
            self.headers.get("Sec-Fetch-Site") != "cross-site")

    def do_GET(self):
        if not self.origin_ok():
            return self.fail(403, "Host or origin not allowed.")
        asset = ROUTES.get(self.path)
        if not asset:
            return self.fail(404, "Not found.")
        self.send_body(200, (HERE / asset[0]).read_bytes(), asset[1])

    def do_POST(self):
        if not self.origin_ok():
            return self.fail(403, "Host or origin not allowed.")
        mode = COMMANDS.get(self.path)
        if mode is None:
            return self.fail(404, "Not found.")
        if self.headers.get_content_type() != "application/json":
            return self.fail(415, "Use application/json.")
        lengths = self.headers.get_all("Content-Length", [])
        if self.headers.get("Transfer-Encoding") or len(lengths) != 1:
            return self.fail(400, "Supply one Content-Length.")
        if not lengths[0].isascii() or not lengths[0].isdecimal() or len(lengths[0]) > 10:
            return self.fail(400, "Invalid Content-Length.")
        size = int(lengths[0])
        if size > BODY_LIMIT:
            return self.fail(413, "Request exceeds 64 KiB.")
        try:
            raw = self.rfile.read(size)
            if len(raw) != size:
                raise ValueError()
            obj = json.loads(raw.decode("utf-8"))
            if not isinstance(obj, dict) or set(obj) != {"old", "new"} or not all(
                    isinstance(v, str) for v in obj.values()):
                raise ValueError()
            old, new = (obj[k].encode("utf-8") for k in ("old", "new"))
        except (ValueError, UnicodeError, RecursionError):
            return self.fail(400, "Expected an object with old and new document source strings.")
        except (socket.timeout, TimeoutError):
            return self.fail(408, "Timed out reading the request.")
        if max(len(old), len(new)) > SCHEMA_LIMIT:
            return self.fail(413, "Each document must be at most 24 KiB.")
        if not self.server.jobs.acquire(blocking=False):
            return self.fail(429, "The verifier is busy. Please retry.")
        try:
            self.send_body(200, check(self.server.binary, mode, old, new))
        except Problem as exc:
            self.fail(exc.status, str(exc))
        finally:
            self.server.jobs.release()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", required=True, help="Path to the native schemafits executable")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--public-origin", help="Exact HTTPS origin of an optional same-host reverse proxy")
    args = parser.parse_args()
    if os.name != "posix":
        parser.error("POSIX resource limits are required; on Windows use WSL.")
    candidate = Path(args.bin).expanduser()
    binary = candidate.resolve() if candidate.is_file() else shutil.which(args.bin)
    if not binary or not os.access(binary, os.X_OK):
        parser.error("--bin must name an executable file")
    binary = Path(binary).resolve(strict=True)
    if not 0 <= args.port <= 65535:
        parser.error("port must be between 0 and 65535")
    if args.public_origin:
        u = urlsplit(args.public_origin)
        if not u.hostname or u.username or u.password or u.scheme != "https" or (
                args.public_origin != "https://" + u.netloc):
            parser.error("--public-origin requires an exact https://host[:port] origin without a path")
    with Server(args.port, binary, args.public_origin) as server:
        print(f"SchemaFits Lab: http://127.0.0.1:{server.server_address[1]}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--worker":
        worker(sys.argv[2], sys.argv[3])
    else:
        main()
