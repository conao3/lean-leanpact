#!/usr/bin/env python3
"""Run the evidence and recursive-reference CLI contract against a real binary."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from jsonschema import Draft202012Validator

BINARY = Path(sys.argv[1]).resolve()
INTEGER = {"type": "integer"}


def at(doc, pointer):
    assert pointer == "" or pointer.startswith("/")
    for raw in pointer.split("/")[1:]:
        k = raw.replace("~1", "/").replace("~0", "~")
        doc = doc[int(k)] if isinstance(doc, list) else doc[k]
    return doc


def schema(n):
    return {"type": "object", "properties": {
        "age": {"type": "integer", "minimum": n}, "child": {"$ref": "#"}},
        "required": ["age"]}


def probe(root, old, new, code, *, witness=None, pointer=None, instance=None,
          reason=None, why=None, precise=None, registry=None, text=False):
    a, b = root / "old.json", root / "new.json"
    a.write_text(json.dumps(old))
    b.write_text(json.dumps(new))
    args = [BINARY, "check"]
    if registry is not None:
        path = root / "registry.json"
        path.write_text(json.dumps(registry))
        args += ["--registry", path]
    cmd = subprocess.run([*args, "--json", a, b], capture_output=True, text=True, timeout=35)
    assert cmd.returncode == code, (old, new, cmd.returncode, cmd.stdout, cmd.stderr)
    out = json.loads(cmd.stdout)
    assert out["result"] == ("compatible", "incompatible", "unknown", "error")[code]
    if code == 1:
        v = out["counterexample"]
        assert Draft202012Validator(old).is_valid(v) and not Draft202012Validator(new).is_valid(v)
        d = out["diagnostic"]
        assert d["oldAccepted"] is True and d["newAccepted"] is False
        assert "expected" in d and "actual" in d
        if d["precise"]:
            at(new, d["schemaPointer"])
            at(v, d["instancePointer"])
        if witness is not None:
            assert v == witness, out
        if precise is not None:
            assert d["precise"] is precise, d
        if pointer is not None:
            assert d["schemaPointer"] == pointer, d
        if instance is not None:
            assert d["instancePointer"] == instance, d
        if reason:
            assert reason in d["reason"], d
        if text:
            human = subprocess.run([*args, a, b], capture_output=True, text=True, timeout=35)
            assert human.returncode == 1 and d["reason"] in human.stdout
            assert "#" + pointer in human.stdout and "expected:" in human.stdout
    if why:
        assert out["reasonCode"] == why, out


def main(root):
    probe(root, {"const": [{"a/b~c": 17}]},
          {"items": {"properties": {"a/b~c": {"minimum": 18}}}}, 1,
          pointer="/items/properties/a~1b~0c/minimum", instance="/0/a~1b~0c", text=True)
    probe(root, {"const": {}}, {"required": ["id"]}, 1, pointer="/required", instance="")
    probe(root, {"const": {"x/y": None}}, {"additionalProperties": False}, 1,
          pointer="/additionalProperties", instance="/x~1y")
    probe(root, {"type": "object"}, {"properties": {"email": {"type": "string"}}},
          1, pointer="/properties/email/type", instance="/email", reason="optional")
    probe(root, {"const": 4}, {"not": {"type": "integer"}}, 1, precise=False)
    probe(root, schema(17), schema(17), 0)
    probe(root, schema(17), schema(18), 1, witness={"age": 17},
          pointer="/properties/age/minimum", instance="/age")
    probe(root, schema(18), schema(17), 0)
    # Different local scalar constraints, two declared self-children, and
    # additionalProperties:false are all in the certified grammar.
    p, q = schema(18), schema(17)
    for tree in (p, q):
        tree["properties"]["sibling"] = {"$ref": "#"}
        tree["additionalProperties"] = False
    probe(root, p, q, 0)
    deep = {"age": 18}
    for _ in range(8):
        deep = {"age": 19, "child": deep}
    assert Draft202012Validator(p).is_valid(deep) and Draft202012Validator(q).is_valid(deep)
    # A negative position reverses inclusion and must not produce a certificate.
    probe(root, {"not": schema(18)}, {"not": schema(17)}, 1, witness={"age": 17})

    bad = {"$ref": "#"}
    probe(root, bad, bad, 2, why="reference")
    # A guarded prefix does not make a non-productive same-value subcycle safe.
    bad = {"properties": {"p": {"$ref": "#/$defs/a"}}, "$defs": {"a": {"$ref": "#/$defs/a"}}}
    probe(root, bad, bad, 2, why="reference")
    bad = {"properties": {"x": {"$ref": "#"}, "y": {"$ref": "not-in-registry"}}}
    probe(root, bad, bad, 2, why="reference")
    bad = {"properties": {"x": {"$ref": "#"}}, "surprise": 1}
    probe(root, bad, bad, 2)
    bad = {"properties": {"x": {"$ref": "#"}}, "required": 123}
    probe(root, bad, bad, 3)
    for bad in [{"$ref": "#/$defs/missing"}, {"$ref": "#no-such-anchor"}]:
        probe(root, bad, bad, 3 if "$defs" in bad["$ref"] else 2)
    dynamic = {"$dynamicAnchor": "node", "properties": {"kid": {"$dynamicRef": "#node"}}}
    probe(root, dynamic, dynamic, 0)
    dynamic = {"$dynamicAnchor": "node", "$dynamicRef": "#node"}
    probe(root, dynamic, dynamic, 2, why="reference")
    ref = {"$ref": "https://example.org/tree"}
    probe(root, ref, ref, 0, registry={ref["$ref"]: schema(3)})
    # A negative recursive context cannot use the positive inclusion rule.
    # A concrete counterexample is still valid after exact-depth rechecking.
    probe(root, {"not": schema(28)}, {"not": schema(17)}, 1, witness={"age": 17}, precise=False)
    probe(root, True, {"unsupportedTestKeyword": 0}, 2, why="unsupported-keyword")
    for bad in [{"limit foo": 1}, {"resource boundary": 1},
                {"properties": {"budget x": {"custom": 1}}}]:
        probe(root, True, bad, 2, why="unsupported-keyword")
        probe(root, bad, True, 2, why="unsupported-keyword")
    probe(root, True, {"pattern": "a{64}"}, 1)
    for pattern, code in [("a{65}", "resource-limit"), ("a{1,65}", "resource-limit"),
                          ("((a{10}){10}){10}", "resource-limit"), ("(?=a)", "unsupported-keyword")]:
        probe(root, True, {"pattern": pattern}, 2, why=code)
        probe(root, {"patternProperties": {pattern: True}}, True, 2, why=code)
    probe(root, {"pattern": "a{65}"}, {"$ref": "missing"}, 2, why="reference")
    print("Diagnostic, guarded recursion and serialization checks passed.")


if __name__ == "__main__":
    # Allow CI or a scratch harness to put all temporary inputs in its own TMPDIR.
    with tempfile.TemporaryDirectory() as td:
        main(Path(td))
