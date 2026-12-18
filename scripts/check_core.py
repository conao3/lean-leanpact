#!/usr/bin/env python3
"""Exercise proved inclusion rules through the public SchemaFits CLI."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    binary = str(Path(sys.argv[1]).resolve())
    overlapping = {"oneOf": [{"type": "number"}, {"type": "integer"}]}
    unevaluated = {
        "anyOf": [
            {"properties": {"a": {"type": "string"}}},
            {"properties": {"b": {"type": "integer"}}},
        ],
        "unevaluatedProperties": False,
    }
    nullable = {"type": ["string", "null"]}
    nullable_union = {"anyOf": [{"type": "string"}, {"type": "null"}]}
    ints = {"type": "integer"}
    adjacent = {"anyOf": [{"maximum": 0}, {"minimum": 1}]}
    real_gap = {"anyOf": [{"maximum": 0}, {"minimum": 2}]}
    three_bands = {
        "anyOf": [
            {"allOf": [{"minimum": -2}, {"exclusiveMaximum": 1}]},
            {"minimum": 1, "maximum": 2},
            {"minimum": 3},
        ],
    }
    lattice = {"type": "integer", "minimum": 1, "multipleOf": 10}
    nonfinite = {"type": "integer", "multipleOf": 7}
    same_with_enum = {
        "oneOf": [
            {"const": {"a": [{"b": "z"}]}},
            {"type": "object", "required": ["a"]},
        ]
    }
    cases = [
        ("overlapping oneOf identity", overlapping, overlapping, "compatible"),
        ("unevaluated identity", unevaluated, unevaluated, "compatible"),
        ("nested const identity", same_with_enum, same_with_enum, "compatible"),
        ("nullable split", nullable, nullable_union, "compatible"),
        ("nullable split reverse", nullable_union, nullable, "compatible"),
        ("nullable narrowing", nullable, {"type": "string"}, "incompatible"),
        ("integer adjacent intervals", ints, adjacent, "compatible"),
        ("integer gap", ints, real_gap, "incompatible"),
        ("three integer bands", {"type": "integer", "minimum": -2}, three_bands, "compatible"),
        ("same split is not a rational cover", {"type": "number"}, adjacent, "incompatible"),
        ("positive multiple lower bound", lattice, {"minimum": 10}, "compatible"),
        ("positive multiple narrowing", lattice, {"minimum": 11}, "incompatible"),
        (
            "negative multiple upper bound",
            {"type": "integer", "exclusiveMaximum": -12, "multipleOf": 10},
            {"maximum": -20},
            "compatible",
        ),
        (
            "fractional multiple bounds",
            {"type": "number", "exclusiveMinimum": 0.5, "maximum": 0.9, "multipleOf": 0.25},
            {"const": 0.75},
            "compatible",
        ),
        (
            "different lattices in anyOf unsupported by interval partition",
            nonfinite,
            {"anyOf": [{"multipleOf": 14}, {"not": {"multipleOf": 14}}]},
            "unknown",
        ),
        (
            "conjunction equivalent to typed lower bound",
            {"allOf": [{"type": "integer"}, {"minimum": 1}]},
            {"type": "integer", "minimum": 1},
            "compatible",
        ),
        (
            "typed lower bound implies conjunction",
            {"type": "integer", "minimum": 1},
            {"allOf": [{"type": "integer"}, {"minimum": 1}]},
            "compatible",
        ),
        ("class implies alternation", {"pattern": "^[ab]$"}, {"pattern": "^(a|b)$"}, "compatible"),
        ("alternation implies class", {"pattern": "^(a|b)$"}, {"pattern": "^[ab]$"}, "compatible"),
        ("one-or-more class", {"pattern": "^[a-c]+$"}, {"pattern": "^([ab]|c)+$"}, "compatible"),
        ("negative class partitions", {"pattern": "^[^a-c]+$"}, {"pattern": "^[^abc]+$"}, "compatible"),
        ("star and optional prefix", {"pattern": "^a*$"}, {"pattern": "^a?a*$"}, "compatible"),
        ("star and optional prefix reverse", {"pattern": "^a?a*$"}, {"pattern": "^a*$"}, "compatible"),
        ("different regex coverage", {"pattern": "^[abc]+$"}, {"pattern": "^[ab]+$"}, "incompatible"),
    ]
    codes = {"compatible": 0, "incompatible": 1, "unknown": 2}
    with tempfile.TemporaryDirectory() as folder:
        old, new = (Path(folder, name) for name in ("old.json", "new.json"))
        for label, source, target, expected in cases:
            old.write_text(json.dumps(source), encoding="utf-8")
            new.write_text(json.dumps(target), encoding="utf-8")
            run = subprocess.run(
                [binary, "check", "--json", old, new],
                capture_output=True,
                text=True,
                check=False,
                timeout=30,
            )
            result = json.loads(run.stdout)
            assert (run.returncode, result["result"]) == (codes[expected], expected), (
                label,
                run.returncode,
                result,
                run.stderr,
            )
    print(f"SchemaFits core inclusion: {len(cases)} cases passed")


if __name__ == "__main__":
    main()
