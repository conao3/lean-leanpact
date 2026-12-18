#!/usr/bin/env python3
"""Check the bidirectional CLI using independent Draft 2020-12 validation."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator


def main(binary):
    integer = {"type": "integer"}
    minimum = {**integer, "minimum": 1}
    one = {"enum": [1]}
    recursive = {"type": "object", "properties": {"child": {"$ref": "#"}}}
    big = 9007199254740993123456789
    cases = [
        (integer, {"anyOf": [{**integer, "maximum": 0}, minimum]}, "equivalent"),
        ({"type": "integer", "exclusiveMinimum": 0}, minimum, "equivalent"),
        ({"enum": [None, 7, "a"]}, {"enum": ["a", 7, None]}, "equivalent"),
        (one, minimum, "widened"),
        ({"type": "object"}, {"type": "object", "required": ["id"]}, "narrowed"),
        ({"const": big}, {"const": big + 1}, "incomparable"),
        ({"type": "null"}, {"type": "boolean"}, "incomparable"),
        ({"const": {"child": 7}}, recursive, "different"),
        ({"const": {}}, recursive, "unknown"),
        ({"pattern": "(?=foo)"}, integer, "unknown"),
        ({"type": "missing"}, one, "error"),
    ]
    codes = {"equivalent": 0, "unknown": 2, "error": 3}
    swap = {"widened": "narrowed", "narrowed": "widened"}
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        a, b, registry = (Path(tmp, name) for name in ("a", "b", "registry"))
        for x, y, change in cases:
            prior = None
            for src, dst, expected in [(x, y, change), (y, x, swap.get(change, change))]:
                a.write_text(json.dumps(src))
                b.write_text(json.dumps(dst))
                run = subprocess.run([binary, "diff", "--json", a, b], capture_output=True,
                                     text=True, timeout=20)
                report = json.loads(run.stdout)
                assert report["change"] == expected, (src, dst, report)
                assert run.returncode == codes.get(expected, 1), report
                assert report["result"] == ["compatible", "incompatible", "unknown", "error"][run.returncode]
                assert json.loads(run.stdout) == report and not run.stderr
                if prior:
                    assert report["forward"] == prior["reverse"] and report["reverse"] == prior["forward"]
                prior = report
                for name, old, new in [("forward", src, dst), ("reverse", dst, src)]:
                    detail = report[name]
                    assert ("counterexample" in detail) == (detail["result"] == "incompatible")
                    if "counterexample" in detail:
                        witness = detail["counterexample"]
                        assert Draft202012Validator(old).is_valid(witness)
                        assert not Draft202012Validator(new).is_valid(witness)
                count += 1
        a.write_text('{"$ref":"https://example.com/entry"}')
        b.write_text(json.dumps(one))
        registry.write_text(json.dumps({"https://example.com/entry": minimum}))
        text = subprocess.run([binary, "diff", "--registry", registry, a, b],
                              capture_output=True, text=True, timeout=20)
        assert text.returncode == 1 and text.stdout.startswith("narrowed:"), text
        assert "old → new: incompatible" in text.stdout and "new → old: compatible" in text.stdout
        assert "minimum witnessCost" in text.stdout
    print(f"Diff: {count} directional reports with independently validated witnesses, plus registry text.")


if __name__ == "__main__":
    main(sys.argv[1])
