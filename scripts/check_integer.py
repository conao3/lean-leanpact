#!/usr/bin/env python3
"""Differential tests for exact integer inclusion and least-magnitude separators."""

import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator as Validator


INT = {"type": "integer"}


def generated(rng, depth):
    """Every atomic predicate is constant on each tail beyond ±10."""
    if depth == 0 or rng.randrange(4) == 0:
        choice = rng.choice(["minimum", "maximum", "exclusiveMinimum", "exclusiveMaximum",
                             "enum", "const", "type"])
        if choice == "type":
            return {"type": rng.choice(["integer", "string", "number", "boolean"])}
        if choice == "enum":
            return {"enum": rng.sample(list(range(-8, 9)) + [None, "x", 1.5], 4)}
        return {choice: rng.randint(-18, 18) / 2}
    key = rng.choice(["oneOf", "anyOf", "allOf", "not", "if"])
    child = lambda: generated(rng, depth - 1)
    if key == "not":
        return {"not": child()}
    if key == "if":
        return {"if": child(), "then": child(), "else": child()}
    left, right = child(), child()
    if key == "oneOf" and rng.randrange(3) == 0:
        return {"oneOf": [left, left, right]}
    return {key: [left, right]}


def fixed():
    """Expected minimum absolute value, or None for inclusion."""
    large = 10**60
    yield INT, {"oneOf": [{"maximum": -1}, {"minimum": 0}]}, None
    yield INT, {"oneOf": [{"maximum": 123}, {"minimum": 123}]}, 123
    yield INT, {"oneOf": [{"minimum": -2}, {"maximum": 3}, {"const": 0}]}, 0
    yield INT, {"oneOf": [{"exclusiveMaximum": 2.5}, {"exclusiveMinimum": 2.5}]}, None
    yield INT, {"not": {"anyOf": [{"const": -large}, {"const": large + 1}]}}, large
    yield INT, {"anyOf": [{"exclusiveMaximum": -large}, {"minimum": -large + 1}]}, large
    yield INT, {"anyOf": [{"maximum": large - 1}, {"exclusiveMinimum": large}]}, large
    yield INT, {"if": {"minimum": 0}, "then": {"minimum": -1}, "else": {"maximum": 0}}, None
    yield INT, {"if": {"maximum": -42}, "then": {"maximum": -45}}, 42
    yield INT, {"not": {"enum": [{"n": 4}, "x", -19, 102, None, 3.14]}}, 19
    yield INT, {"not": {"enum": [None, False, 1.5, [], {}]}}, None
    yield {"oneOf": [INT, INT]}, False, None
    yield {"anyOf": [{"const": 31}, {**INT, "minimum": 37}]}, {"minimum": 31}, None
    yield {"if": {"minimum": 0}, "then": INT, "else": INT}, {"not": {"const": -7}}, 7
    yield {**INT, "not": {"oneOf": [{"minimum": 2}, {"maximum": 0}]}}, {"const": 1}, None
    yield {**INT, "oneOf": [{"minimum": 2}, {"maximum": 0}]}, {"not": {"const": 1}}, None


def run(binary, totals, root, old, new, minimum):
    paths = [root / "old.json", root / "new.json"]
    for path, schema in zip(paths, (old, new)):
        path.write_text(json.dumps(schema), encoding="utf-8")
    p = subprocess.run([binary, "check", "--json", *paths], capture_output=True, text=True, timeout=20)
    out = json.loads(p.stdout)
    expected = (0, "compatible") if minimum is None else (1, "incompatible")
    assert (p.returncode, out["result"]) == expected, (old, new, out, minimum)
    if minimum is not None:
        w = out["counterexample"]
        assert type(w) is int and abs(w) == minimum, (old, new, w, minimum)
        assert out.get("minimality") == {
            "proven": True, "metric": "witnessCost", "cost": 1 + w.bit_length()
        }, out
        assert Validator(old).is_valid(w) and not Validator(new).is_valid(w), (old, new, w)
    totals[p.returncode] += 1


def main(binary):
    rng = random.Random(17)
    totals = [0, 0]
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        for old, new, minimum in fixed():
            run(binary, totals, root, old, new, minimum)
        for _ in range(64):
            # Double negation also exercises the non-enumerated source path.
            old, new = {**INT, "not": {"not": generated(rng, 3)}}, generated(rng, 3)
            src, dst = Validator(old), Validator(new)
            gaps = [abs(z) for z in range(-11, 12) if src.is_valid(z) and not dst.is_valid(z)]
            run(binary, totals, root, old, new, min(gaps, default=None))
    print(f"Integer partition: {sum(totals)} checks, {totals[0]} inclusions, "
          f"{totals[1]} minimum-magnitude witnesses.")


if __name__ == "__main__":
    main(sys.argv[1])
