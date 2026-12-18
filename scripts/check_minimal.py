#!/usr/bin/env python3
"""Compute independent lower bounds for the CLI's global witness certificates."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator


def witness_cost(value):
    """Compute the public cost metric on parsed values without using the checker."""
    if isinstance(value, dict):
        return 1 + sum(len(key) + witness_cost(child) for key, child in value.items())
    if isinstance(value, list):
        return 1 + sum(map(witness_cost, value))
    if isinstance(value, str):
        return 1 + len(value)
    if value is None or isinstance(value, bool):
        return 1
    number = Fraction(str(value))
    return 1 + number.numerator.bit_length() + (number.denominator.bit_length() - 1)


def invoke(binary, root, old, new):
    old_file, new_file = root / "old.json", root / "new.json"
    old_file.write_text(json.dumps(old, ensure_ascii=False), encoding="utf-8")
    new_file.write_text(json.dumps(new, ensure_ascii=False), encoding="utf-8")
    p = subprocess.run([binary, "check", "--json", old_file, new_file], timeout=30,
                       capture_output=True, text=True, encoding="utf-8")
    assert p.returncode in (0, 1), (old, new, p.returncode, p.stderr, p.stdout)
    out = json.loads(p.stdout)
    assert out["result"] == ("compatible", "incompatible")[p.returncode], out
    return out


def verify(binary, root, old, new, cover):
    # Coverage is known by construction for each test. Filter the whole cover
    # using an independent validator, including active sibling constraints.
    source, target = Draft202012Validator(old), Draft202012Validator(new)
    costs = [witness_cost(v) for v in cover if source.is_valid(v) and not target.is_valid(v)]
    out = invoke(binary, root, old, new)
    if not costs:
        assert out["result"] == "compatible" and "minimality" not in out, out
        return False
    assert out["result"] == "incompatible", out
    witness = out["counterexample"]
    assert source.is_valid(witness) and not target.is_valid(witness), (old, new, out)
    assert witness_cost(witness) == min(costs), (old, new, out, costs)
    assert out["minimality"] == {"proven": True, "metric": "witnessCost", "cost": min(costs)}, out
    return True


def finite_cases():
    # A greedy deletion or magnitude reduction cannot turn an object into a string.
    # No matter which element comes first, the single character is globally cheaper.
    trap = [{"request": {"items": [1, 2, 3]}}, "q"]
    for values in (trap, trap[::-1]):
        yield {"enum": values}, False, values

    # Exact decimals, arbitrary precision integers, Unicode code points, object
    # order and repeated array elements all have observable costs.
    for v in [-123456789012345678901234567890, -0.125, 0, 0.25, "🐈", "e\u0301",
              {"猫": [{"b": 3, "a": True}, "🐈"]}, [1, 1, 1], {"a": 0, "b": 0}]:
        yield {"const": v}, False, [v]
    yield {"const": {"a": 1, "b": 2}}, {"const": {"b": 2, "a": 1}}, [{"a": 1, "b": 2}]

    fields = [{"deep": {"a": 15}}, {"x": False}, {}, 0]
    # The cheapest members of the enum are filtered out by the rest of OLD.
    yield {"allOf": [{"enum": fields}, {"type": "object", "minProperties": 1}]}, False, fields
    yield {"allOf": [{"enum": fields}, {"properties": {"x": True}}],
           "unevaluatedProperties": False}, {"type": "integer"}, fields
    values = [{"padding": ["a", "b"]}, "zz", "a"]
    for keyword in ("anyOf", "oneOf"):
        yield {keyword: [{"enum": values[:2]}, {"const": "a"}]}, False, values
    # A union of candidates does not suffice to decide oneOf. The overlap
    # fails OLD and is therefore unavailable as a witness despite its lower cost.
    yield {"oneOf": [{"enum": [0, "aaa"]}, {"enum": [0, 5]}]}, False, [0, "aaa", 5]
    yield {"anyOf": [{"const": {"child": {}}}, {"const": {"child": 1}}]}, {
        "type": "object", "properties": {"child": {"$ref": "#"}}}, [{"child": {}}, {"child": 1}]

    # The inert branch can contain cheaper values which do not satisfy the
    # guard. Exact checking must respect the original control flow.
    yield {"if": {"type": "string"}, "then": {"enum": [0, "long"]},
           "else": {"enum": ["", 2]}}, False, [0, "long", "", 2]
    yield {"allOf": [{"if": {"const": True}, "then": {"const": True},
                      "else": {"anyOf": [{"const": False}, {"const": "s"}]}}]}, {
        "type": "boolean"}, [True, False, "s"]

    # Exhaust every nonempty subdomain in both traversal orders. This includes
    # ties and cases with no separator at all.
    pool = [None, -7, "a", [False, True]]
    for n in range(1, len(pool) + 1):
        for group in combinations(pool, n):
            for order in (list(group), list(reversed(group))):
                for target in (False, {"enum": [None, "a"]}):
                    yield {"enum": order}, target, order


def main(binary):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        total = certified = 0
        for old, new, cover in finite_cases():
            certified += verify(binary, root, old, new, cover)
            total += 1
        # Exercise the integer partition's proof and a bounded independent oracle.
        interval = {"type": "integer", "minimum": -64, "maximum": 64}
        for lower, upper in [(-32, -19), (0, 0), (8, 50), (-20, 31), (100, 120)]:
            excludes = {"not": {"minimum": lower, "maximum": upper}}
            certified += verify(binary, root, interval, excludes, range(-64, 65))
            total += 1
        # Both integers cost five units. Magnitude must still break the tie
        # in the integer fragment, even when the enum lists the bigger one first.
        for numbers in ([12, 10], [10, 12], [-12, -10], [-10, -12]):
            source = {"type": "integer", "enum": numbers}
            out = invoke(binary, root, source, False)
            assert abs(out["counterexample"]) == 10, out
            assert out["minimality"] == {"proven": True, "metric": "witnessCost", "cost": 5}, out
            total += 1
            certified += 1
        # The general search can find a locally reduced witness but is not a
        # certificate of optimality. Avoid claiming a proof for that path.
        out = invoke(binary, root, {"type": "object"}, {"required": ["x"]})
        assert out["result"] == "incompatible" and "minimality" not in out, out
        print(f"Exact domains: {total} comparisons, {certified} globally minimal witnesses; "
              "heuristic witness has no certificate.")


if __name__ == "__main__":
    main(sys.argv[1])
