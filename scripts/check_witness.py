#!/usr/bin/env python3
"""Cross-check generated and minimized witnesses with Draft 2020-12 jsonschema."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator as Validator


def string(pattern):
    return {"type": "string", "pattern": pattern}


def obj(props, required=()):
    return {"type": "object", "properties": props, "required": list(required)}


def guarded(limit):
    return {"if": {"properties": {"id": {"minimum": limit}}, "required": ["id"]},
            "then": {"required": ["note"]}}


def main(binary):
    two, three = (string(f"^[A-Z]{{{n}}}[0-9]{{4}}$") for n in (2, 3))
    zip5 = string("^[0-9]{5}$")
    zip9 = string("^[0-9]{5}(-[0-9]{4})?$")
    threshold = obj({"id": {"type": "integer"}}, ["id"])
    optional_pair = obj({"kind": {"enum": ["report", "draft"]}, "score": {"type": "integer"}})
    guard = {"if": obj({"kind": {"const": "report"}, "score": {"minimum": 147}}, ["kind", "score"]),
             "then": {"required": ["note"]}}
    # The source lists the largest witness first. Every accepted shrink must
    # remain a member of the old enum, even when editing a nested location.
    long = {"data": [{"noise": True, "count": 128}, "extra"], "padding": False}
    forms = [long, {"data": long["data"]}, {"data": [long["data"][0]]},
             {"data": [{"count": 128}]}, {"data": [{"count": 64}]}, {"data": [{"count": 0}]}]
    words = [{"word": w} for w in ("alphabet", "alph", "al", "a")]
    cases = [
        ("two vs three", two, three, "AA0000"),
        ("three vs two", three, two, "AAA0000"),
        ("ZIP plus four", zip9, zip5, "00000-0000"),
        ("character partition", string("^[a-f]{6}$"), string("^[a-e]{6}$"), None),
        ("disjunctive patterns", {"anyOf": [two, three]}, two, "AAA0000"),
        ("conditional required", threshold, guarded(100), {"id": 100}),
        ("nonseed conditional", threshold, guarded(753), {"id": 753}),
        ("joined guards", optional_pair, guard, {"kind": "report", "score": 147}),
        ("nested guards", obj({"x": threshold}, ["x"]), obj({"x": guarded(621)}), {"x": {"id": 621}}),
        ("nested regex", obj({"token": two}, ["token"]), obj({"token": three}), {"token": "AA0000"}),
        ("nested minimization", {"enum": forms}, False, forms[-1]),
        ("string shrinking", {"enum": words}, False, words[-1]),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for label, old, new, expected in cases:
            for name, schema in (("old", old), ("new", new)):
                (root / name).write_text(json.dumps(schema), encoding="utf-8")
            args = [binary, "check", "--json", str(root / "old"), str(root / "new")]
            p = subprocess.run(args, text=True, capture_output=True, timeout=60, check=False)
            assert p.returncode == 1, (label, p.returncode, p.stdout, p.stderr)
            out = json.loads(p.stdout)
            assert out["result"] == "incompatible", (label, out)
            witness = out["counterexample"]
            assert Validator(old).is_valid(witness), (label, "rejected by old", witness)
            assert not Validator(new).is_valid(witness), (label, "accepted by new", witness)
            if expected is not None:
                assert witness == expected, (label, witness, expected)
            print(f"{label}: {json.dumps(witness, ensure_ascii=True)}")
    print(f"Verified {len(cases)} witnesses with python-jsonschema.")


if __name__ == "__main__":
    main(os.path.abspath(sys.argv[1]))
