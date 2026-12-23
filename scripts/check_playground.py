#!/usr/bin/env python3
"""Exercise the loopback transport and native Lean verdicts (no third-party packages)."""
import http.client
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
BIN = Path(sys.argv.pop(1)).resolve(strict=True)
BIG = "9007199254740993123456789"


class LabTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proc = subprocess.Popen(
            [sys.executable, "-B", str(ROOT / "playground/server.py"), "--bin", str(BIN),
             "--port", "0", "--public-origin", "https://lab.example"],
            stdout=subprocess.PIPE, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
            text=True)
        cls.addClassCleanup(cls.proc.stdout.close)
        cls.addClassCleanup(cls.stop)
        addr = urlsplit(cls.proc.stdout.readline().strip().split()[-1])
        assert addr.hostname == "127.0.0.1"
        cls.port = addr.port

    @classmethod
    def stop(cls):
        cls.proc.terminate()
        cls.proc.wait(timeout=5)

    def fetch(self, method, path, body=None, headers=None):
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=10)
        try:
            conn.request(method, path, body=body, headers=headers or {})
            response = conn.getresponse()
            return response.status, response.read(), response.headers
        finally:
            conn.close()

    def request(self, obj, **headers):
        status, raw, _ = self.fetch("POST", "/api/check", json.dumps(obj),
                                    {"Content-Type":"application/json", **headers})
        return status, json.loads(raw)

    def test_static_allowlist(self):
        for path in ["/", "/lab.css", "/lab.js", "/?ref=readme"]:
            with self.subTest(path=path):
                status, body, headers = self.fetch("GET", path)
                self.assertEqual(status, 200)
                self.assertGreater(len(body), 0)
                self.assertIn("frame-ancestors 'none'", headers["Content-Security-Policy"])
        for path in ["/", "/?ref=readme", "/lab.js"]:
            with self.subTest(head=path):
                status, body, headers = self.fetch("HEAD", path)
                self.assertEqual(status, 200)
                self.assertEqual(body, b"")
                self.assertGreater(int(headers["Content-Length"]), 0)
        self.assertEqual(self.fetch("HEAD", "/server.py")[0], 404)
        for path in ["/server.py", "/../Main.lean", "/%2e%2e/README.md", "/api/check"]:
            self.assertEqual(self.fetch("GET", path)[0], 404)

    def test_engine_statuses(self):
        cases = [
            ('{"type":"object"}', '{"type":"object","properties":{"nickname":{"type":"string"}}}', "incompatible"),
            ('{"type":"integer","minimum":17}', '{"type":"integer","minimum":18}', "incompatible"),
            ('{"type":"integer","minimum":10}', '{"type":"integer","minimum":0}', "compatible"),
            ('{"type":"string"}', '{"pattern":"(?=abc)"}', "unknown"),
            ("false", "true", "compatible"), ("true", "false", "incompatible"),
            ('{"$ref":"https://unresolved.invalid/schema"}', "false", "unknown"),
            ("{", "true", "error")]
        for old, new, expected in cases:
            with self.subTest(old=old, new=new):
                status, data = self.request({"old":old,"new":new})
                self.assertEqual(status, 200, data)
                self.assertEqual(data.get("result"), expected, data)
                if expected == "incompatible":
                    self.assertIn("counterexample", data)
                    if '"nickname"' in new:
                        self.assertIn("nickname", data["counterexample"])
                        self.assertNotIsInstance(data["counterexample"]["nickname"], str)
                    if 'minimum":18' in new:
                        self.assertEqual(data["counterexample"], 17)

    def test_comparison_modes(self):
        headers = {"Content-Type":"application/json"}
        pair = {"old": '{"const":' + BIG + '}', "new": '{"const":null}'}
        status, raw, _ = self.fetch("POST", "/api/diff", json.dumps(pair), headers)
        r = json.loads(raw)
        self.assertEqual((status, r["change"]), (200, "incomparable"))
        self.assertEqual(r["forward"]["counterexample"], int(BIG))
        self.assertIsNone(r["reverse"]["counterexample"])
        self.assertTrue(r["reverse"]["minimality"]["proven"])
        api = ROOT / "examples/openapi"
        pair = {"old":(api / "nullable-30.yaml").read_text(), "new":(api / "nullable-31.yaml").read_text()}
        status, raw, _ = self.fetch("POST", "/api/openapi", json.dumps(pair), headers)
        r = json.loads(raw)
        self.assertEqual((status,r["result"]), (200,"incompatible"))
        self.assertIsNone(r["findings"][0]["counterexample"])
        self.assertEqual(self.fetch("POST", "/api/validate", json.dumps(pair), headers)[0],404)

    def test_precision(self):
        status, data = self.request({"old":'{"const":' + BIG + '}',"new":"false"})
        self.assertEqual((status, data["counterexample"]), (200, int(BIG)))

    def test_limits(self):
        self.assertEqual(self.request({"old":" " * 26000, "new":"true"})[0], 413)
        self.assertEqual(self.request({"old":" " * 65536, "new":"true"})[0], 413)
        for obj in [{}, {"old":{}, "new":"true"}, {"old":"{}", "new":"true", "path":"/"}]:
            self.assertEqual(self.request(obj)[0], 400)
        self.assertEqual(self.fetch("POST", "/api/check", "{}")[0], 415)
        self.assertEqual(self.fetch("POST", "/api/check", "nope", {"Content-Type":"application/json"})[0], 400)

    def test_origin_binding(self):
        inp = {"old":"true","new":"true"}
        self.assertEqual(self.fetch("GET", "/", headers={"Sec-Fetch-Site": "cross-site",
                                                         "Sec-Fetch-Mode": "navigate"})[0], 200)
        self.assertEqual(self.fetch("GET", "/lab.js", headers={"Sec-Fetch-Site": "cross-site",
                                                               "Sec-Fetch-Mode": "no-cors"})[0], 403)
        self.assertEqual(self.fetch("GET", "/", headers={"Host": "elsewhere.invalid"})[0], 403)
        self.assertEqual(self.request(inp, Origin="https://elsewhere.invalid")[0], 403)
        self.assertEqual(self.request(inp, Host="elsewhere.invalid")[0], 403)
        self.assertEqual(self.request(inp, **{"Sec-Fetch-Site":"cross-site"})[0], 403)
        self.assertEqual(self.request(inp, **{"Sec-Fetch-Site":"cross-site",
                                              "Sec-Fetch-Mode":"navigate"})[0], 403)
        self.assertEqual(self.request(inp, Host="lab.example", Origin="https://other.example")[0], 403)
        self.assertEqual(self.request(inp, Host="lab.example", Origin="https://lab.example")[0], 200)

    def test_log_failures(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            fake = Path(tmp) / "fake-leanpact"
            fake.write_text("#!/bin/sh\nexit 9\n", encoding="utf-8")
            fake.chmod(0o755)
            proc = subprocess.Popen(
                [sys.executable, "-B", str(ROOT / "playground/server.py"), "--bin", str(fake),
                 "--port", "0", "--log-failures"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}, text=True)
            try:
                port = urlsplit(proc.stdout.readline().strip().split()[-1]).port
                conn = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
                try:
                    payload = json.dumps({"old": '{"title":"SECRET_SCHEMA_CANARY"}', "new": "true"})
                    conn.request("POST", "/api/check", body=payload,
                                 headers={"Content-Type": "application/json"})
                    resp = conn.getresponse()
                    resp.read()
                    self.assertEqual(resp.status, 503)
                finally:
                    conn.close()
            finally:
                proc.terminate()
                _, err = proc.communicate(timeout=5)
            self.assertIn("leanpact-playground: failure mode=check reason=resource-or-exit exit=9 signal=none duration_ms=", err)
            self.assertNotIn("SECRET_SCHEMA_CANARY", err)


if __name__ == "__main__":
    unittest.main(verbosity=2)
