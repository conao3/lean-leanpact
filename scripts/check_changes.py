"""Direction-sensitive application changes, separate from singleton conformance tests."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator


def obj(fields, required=(), closed=False):
    schema = {"type": "object", "properties": fields, "required": list(required)}
    if closed:
        schema["additionalProperties"] = False
    return schema


def age(n, recursive=False):
    fields = {"age": {"type": "integer", "minimum": n}}
    if recursive:
        fields["child"] = {"$ref": "#"}
    return obj(fields, ["age"])


def nested(n):
    return {"type": "array", "items": obj({"user": age(n)}, ["user"])}


def pattern(value):
    return {"type": "string", "pattern": value}


def changes():
    string = {"type": "string"}
    integer = {"type": "integer"}
    account = obj({"id": integer}, ["id"])
    with_note = {**account, "if": {"properties": {"id": {"minimum": 100}}},
                 "then": {"required": ["note"]}}
    # Each pair names the expected forward and reverse inclusion, in that order.
    yield "age", age(17), age(18), False, True
    yield "nested", nested(17), nested(18), False, True
    for closed in (True, False):
        old = obj({"id": integer}, ["id"], closed)
        new = obj({"id": integer, "email": string}, ["id"], closed)
        yield f"optional email, closed={closed}", old, new, closed, not closed
    yield "enum", {"enum": ["paid", "free"]}, {"enum": ["free", "paid", "trial"]}, True, False
    yield "nullable", {"type": ["null", "string"]}, {"anyOf": [string, {"type": "null"}]}, True, True
    yield "partition", integer, {"anyOf": [{**integer, "maximum": 0}, {**integer, "minimum": 1}]}, True, True
    yield "ZIP", pattern("^[0-9]{5}$"), pattern("^[0-9]{5}(-[0-9]{4})?$"), True, False
    yield "identifier", pattern("^[A-Z]{2}[0-9]{4}$"), pattern("^[A-Z]{3}[0-9]{4}$"), False, False
    for name, schema in [
        ("overlap", {"oneOf": [integer, {"type": "number"}]}),
        ("unevaluated", {**age(17), "unevaluatedProperties": False}),
        ("self-reference", age(17, True)),
    ]:
        yield name, schema, schema, True, True
    yield "recursive age", age(17, True), age(18, True), False, True
    yield "multiples", {**integer, "minimum": 1, "multipleOf": 10}, {**integer, "minimum": 10}, True, False
    yield "intersection", {"allOf": [integer, {"minimum": 1}]}, {**integer, "minimum": 1}, True, True
    yield "conditional", account, with_note, False, True


def main(binary):
    checks = breaks = 0
    with tempfile.TemporaryDirectory() as tmp:
        old, new = Path(tmp) / "old.json", Path(tmp) / "new.json"
        for name, a, b, forward, reverse in changes():
            cases = [(a, b, forward)] if a == b else [(a, b, forward), (b, a, reverse)]
            for source, target, compatible in cases:
                old.write_text(json.dumps(source), encoding="utf-8")
                new.write_text(json.dumps(target), encoding="utf-8")
                p = subprocess.run([binary, "check", "--json", old, new], timeout=30,
                                   capture_output=True, text=True)
                result = json.loads(p.stdout)
                expected = (0, "compatible") if compatible else (1, "incompatible")
                assert (p.returncode, result["result"]) == expected, (name, source, target, result)
                if not compatible:
                    w = result["counterexample"]
                    assert Draft202012Validator(source).is_valid(w), (name, source, w)
                    assert not Draft202012Validator(target).is_valid(w), (name, target, w)
                    breaks += 1
                checks += 1
    print(f"Application changes: {checks} decisive verdicts, {breaks} independently verified witnesses.")


if __name__ == "__main__":
    main(sys.argv[1])
