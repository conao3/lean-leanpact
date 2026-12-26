"""End-to-end tests for the leanpact CLI.

Runs the binary on examples/cases.json and on error cases, and cross-checks
every verdict against an independent validator (python-jsonschema,
Draft 2020-12):

* an `incompatible` counterexample must be valid under OLD and invalid under NEW;
* a `compatible` verdict is fuzzed: no sampled instance may be valid under OLD
  and invalid under NEW.

Usage: python3 -I scripts/check_cli.py path/to/leanpact
"""

import json
import pathlib
import random
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "examples"
EXIT = {"compatible": 0, "incompatible": 1, "unknown": 2, "error": 3}
FUZZ_SAMPLES = 3000

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL " + msg, file=sys.stderr)


def run(binary, *args):
    p = subprocess.run([binary, *args], capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def valid(schema, inst):
    return Draft202012Validator(schema).is_valid(inst)


def subschemas(schema):
    out = [schema]
    if isinstance(schema, dict):
        out += list(schema.get("properties", {}).values())
        if "additionalProperties" in schema:
            out.append(schema["additionalProperties"])
    return [s for s in out if isinstance(s, dict)]


def probes(schemas):
    nums = {0, 1, -1, 0.5, -0.5, 2, 100}
    lens = {0, 1, 2}
    enums = []
    for s in schemas:
        for sub in subschemas(s):
            for k in ("minimum", "maximum", "exclusiveMinimum", "exclusiveMaximum"):
                if k in sub:
                    v = sub[k]
                    nums |= {v, v - 1, v + 1, v - 0.5, v + 0.5}
            for k in ("minLength", "maxLength", "minItems", "maxItems"):
                if k in sub:
                    lens |= {sub[k], sub[k] + 1, max(sub[k] - 1, 0)}
            enums += sub.get("enum", [])
            if "const" in sub:
                enums.append(sub["const"])
    return sorted(nums), sorted(lens), enums


def keys_of(schemas):
    ks = {"extra"}
    for s in schemas:
        if isinstance(s, dict):
            ks |= set(s.get("properties", {}))
            ks |= set(s.get("required", []))
    return sorted(ks)


def random_scalar(rng, nums, lens, enums):
    c = rng.randrange(8)
    if c == 0:
        return None
    if c == 1:
        return rng.choice([True, False])
    if c in (2, 3):
        return rng.choice(nums)
    if c == 4:
        return "a" * rng.choice(lens)
    if c == 5:
        return [None] * rng.choice(lens)
    if c == 6 and enums:
        return rng.choice(enums)
    return {}


def random_instance(rng, schemas):
    nums, lens, enums = probes(schemas)
    if rng.random() < 0.3:
        return random_scalar(rng, nums, lens, enums)
    keys = keys_of(schemas)
    return {k: random_scalar(rng, nums, lens, enums) for k in keys if rng.random() < 0.6}


def cross_check(label, old, new, out):
    result = out["result"]
    if result == "incompatible":
        w = out["counterexample"]
        if not valid(old, w):
            fail(f"{label}: counterexample {w!r} rejected by OLD (jsonschema)")
        if valid(new, w):
            fail(f"{label}: counterexample {w!r} accepted by NEW (jsonschema)")
    elif result == "compatible":
        rng = random.Random(label)
        accepted = 0
        for _ in range(FUZZ_SAMPLES):
            inst = random_instance(rng, [old, new])
            if valid(old, inst):
                accepted += 1
                if not valid(new, inst):
                    fail(f"{label}: compatible but jsonschema finds {inst!r}")
                    break
        print(f"  fuzz: {accepted}/{FUZZ_SAMPLES} samples accepted by OLD, all accepted by NEW")


def check_case(binary, case):
    old_p, new_p = EXAMPLES / case["old"], EXAMPLES / case["new"]
    label = f"{case['old']} -> {case['new']}"
    code, stdout, _ = run(binary, "check", "--json", str(old_p), str(new_p))
    out = json.loads(stdout)
    print(f"{label}: {out['result']} (exit {code})"
          + (f" {json.dumps(out['counterexample'])}" if "counterexample" in out else ""))
    if out["result"] != case["result"]:
        fail(f"{label}: result {out['result']}, expected {case['result']}")
    if code != EXIT[case["result"]]:
        fail(f"{label}: exit {code}, expected {EXIT[case['result']]}")
    if "counterexample" in case and out.get("counterexample") != case["counterexample"]:
        fail(f"{label}: counterexample {out.get('counterexample')!r}, expected {case['counterexample']!r}")
    if out["result"] in ("compatible", "incompatible"):
        cross_check(label, json.loads(old_p.read_text()), json.loads(new_p.read_text()), out)
    # The text mode must agree on the exit status.
    code_text, _, _ = run(binary, "check", str(old_p), str(new_p))
    if code_text != code:
        fail(f"{label}: text mode exit {code_text} differs from JSON mode {code}")


PAIRS = [
    ({"type": "integer", "minimum": 17}, {"type": "integer", "minimum": 18}),
    ({"type": "integer", "minimum": 18}, {"type": "integer", "minimum": 17}),
    ({"type": "number", "exclusiveMinimum": 0, "maximum": 1.5}, {"type": "number", "minimum": 0, "maximum": 2}),
    ({"type": "number", "minimum": 0, "maximum": 2}, {"type": "number", "exclusiveMinimum": 0, "maximum": 1.5}),
    ({"type": "number", "minimum": 1, "exclusiveMinimum": 1}, {"type": "number", "exclusiveMinimum": 1}),
    ({"type": ["string", "null"], "minLength": 2}, {"type": "string"}),
    ({"type": "string", "minLength": 2, "maxLength": 4}, {"type": "string", "maxLength": 4}),
    ({"type": "string", "maxLength": 4}, {"type": "string", "minLength": 2, "maxLength": 4}),
    ({"enum": [1, 2.5, "x", None, True]}, {"type": ["number", "string", "null", "boolean"]}),
    ({"enum": [1, 2.5, "x", None, True]}, {"type": ["integer", "string", "null", "boolean"]}),
    ({"enum": [True]}, {"enum": [1]}),
    ({"const": 0}, {"type": "integer", "maximum": 0}),
    ({"type": "array", "minItems": 1, "maxItems": 3}, {"type": "array", "maxItems": 2}),
    ({"type": "object", "properties": {"a": {"type": "integer"}}, "additionalProperties": False},
     {"type": "object", "properties": {"a": {"type": "number"}, "b": {"type": "string"}}}),
    ({"type": "object", "properties": {"a": {"type": "number"}, "b": {"type": "string"}}},
     {"type": "object", "properties": {"a": {"type": "integer"}}, "additionalProperties": False}),
    ({"type": "object", "additionalProperties": {"type": "integer"}},
     {"type": "object", "properties": {"n": {"type": "integer", "minimum": 0}}, "additionalProperties": {"type": "number"}}),
    ({"type": "object", "required": ["a", "b"]}, {"type": "object", "required": ["a"]}),
    ({"type": "object", "required": ["a"]}, {"type": "object", "required": ["a", "b"]}),
    ({"type": "object", "properties": {"a": False}}, {"type": "object", "properties": {"a": {"type": "string"}}}),
    (True, {"type": "object"}),
    (False, False),
    # Stage 2: recursive objects, arrays, $ref/$defs, composition, conditionals, multipleOf, object keywords
    ({"type": "object", "properties": {"user": {"type": "object", "properties": {"age": {"type": "integer", "minimum": 18}}, "required": ["age"]}}, "required": ["user"]},
     {"type": "object", "properties": {"user": {"type": "object", "properties": {"age": {"type": "integer", "minimum": 0}}}}, "required": ["user"]}),
    ({"type": "object", "properties": {"user": {"type": "object", "properties": {"age": {"type": "integer", "minimum": 0}}}}},
     {"type": "object", "properties": {"user": {"type": "object", "properties": {"age": {"type": "integer", "minimum": 18}}, "required": ["age"]}}, "required": ["user"]}),
    ({"type": "array", "prefixItems": [{"type": "integer"}], "items": {"type": "string"}},
     {"type": "array", "prefixItems": [{"type": "number"}], "items": {"type": ["string", "null"]}}),
    ({"type": "array", "prefixItems": [{"type": "number"}], "items": {"type": "string"}},
     {"type": "array", "prefixItems": [{"type": "integer"}], "items": {"type": "string"}}),
    ({"type": "array", "uniqueItems": True}, {"type": "array"}),
    ({"type": "array"}, {"type": "array", "uniqueItems": True}),
    ({"type": "array", "contains": {"type": "integer"}, "minContains": 2},
     {"type": "array", "contains": {"type": "number"}, "minContains": 1}),
    ({"type": "integer", "multipleOf": 6}, {"type": "integer", "multipleOf": 3}),
    ({"type": "integer", "multipleOf": 3}, {"type": "integer", "multipleOf": 6}),
    ({"$defs": {"pos": {"type": "integer", "minimum": 1}}, "$ref": "#/$defs/pos"},
     {"type": "integer", "minimum": 0}),
    ({"$defs": {"a/b": {"type": "string", "minLength": 2}}, "$ref": "#/$defs/a~1b", "maxLength": 5},
     {"type": "string", "minLength": 1}),
    ({"allOf": [{"type": "integer", "minimum": 0}, {"type": "integer", "maximum": 10}]},
     {"anyOf": [{"type": "integer", "maximum": 10}, {"type": "string"}]}),
    ({"oneOf": [{"type": "integer"}, {"type": "string"}]},
     {"type": ["integer", "string"]}),
    ({"not": {"type": "string"}}, {"not": {"type": "string", "minLength": 1}}),
    ({"if": {"type": "integer"}, "then": {"minimum": 10}, "else": {"type": "string"}},
     {"if": {"type": "integer"}, "then": {"minimum": 0}, "else": {"type": ["string", "null"]}}),
    ({"type": "object", "minProperties": 2, "maxProperties": 4},
     {"type": "object", "minProperties": 1, "maxProperties": 5}),
    ({"type": "object", "minProperties": 1},
     {"type": "object", "minProperties": 2}),
    ({"type": "object", "propertyNames": {"minLength": 3}},
     {"type": "object", "propertyNames": {"minLength": 1}}),
    ({"type": "object", "dependentRequired": {"a": ["b", "c"]}},
     {"type": "object", "dependentRequired": {"a": ["b"]}}),
    ({"type": "object", "dependentRequired": {"a": ["b"]}},
     {"type": "object", "dependentRequired": {"a": ["b", "c"]}}),
    # Stage 3: verified regex support (pattern and patternProperties)
    ({"type": "string", "pattern": "^[a-z]+$"}, {"type": "string", "pattern": "^[a-z0-9]+$"}),
    ({"type": "string", "pattern": "^[a-z0-9]+$"}, {"type": "string", "pattern": "^[a-z]+$"}),
    ({"type": "string", "pattern": "^foo$"}, {"type": "string", "pattern": "^(foo|bar)$"}),
    ({"type": "string", "pattern": "^(foo|bar)$"}, {"type": "string", "pattern": "^foo$"}),
    ({"type": "string", "pattern": "^a@b$"}, {"type": "string", "pattern": "@"}),
    ({"type": "string", "enum": ["abc", "def"]}, {"type": "string", "pattern": "^[a-z]{3}$"}),
    ({"type": "object", "patternProperties": {"^S_": {"type": "integer"}}},
     {"type": "object", "patternProperties": {"^S_": {"type": "number"}}}),
    ({"type": "object", "patternProperties": {"^S_": {"type": "number"}}},
     {"type": "object", "patternProperties": {"^S_": {"type": "integer"}}}),
    ({"type": "object", "properties": {"id": {"type": "integer"}}, "patternProperties": {"^S_": {"type": "string"}}, "additionalProperties": False},
     {"type": "object", "properties": {"id": {"type": "number"}}, "patternProperties": {"^S_": {"type": ["string", "null"]}}, "additionalProperties": False}),
    # Nested $id resource scoping (both directions)
    ({"const": {"p": "a"}},
     {"$id": "https://example.com/root", "$defs": {"T": True},
      "properties": {"p": {"$id": "child", "$defs": {"T": False}, "$ref": "#/$defs/T"}}}),
    ({"$id": "https://example.com/root", "$defs": {"T": True},
      "properties": {"p": {"$id": "child", "$defs": {"T": False}, "$ref": "#/$defs/T"}}},
     {"const": {"p": "a"}}),
    # ECMA-262 regex conformance (both directions)
    ({"const": "\u00a0"}, {"type": "string", "pattern": "^\\s$"}),
    ({"type": "string", "pattern": "^\\s$"}, {"const": "\u00a0"}),
    ({"const": "\u000b"}, {"type": "string", "pattern": "^\\v$"}),
    ({"type": "string", "pattern": "^\\v$"}, {"const": "f"}),
    ({"const": "f"}, {"type": "string", "pattern": "^\\f$"}),
    ({"type": "string", "pattern": "^\\f$"}, {"const": "f"}),
    ({"const": "\u000c"}, {"type": "string", "pattern": "^\\f$"}),
    ({"const": "b"}, {"type": "string", "pattern": "^[\\b]$"}),
    ({"type": "string", "pattern": "^[\\b]$"}, {"const": "b"}),
    ({"const": "\u0008"}, {"type": "string", "pattern": "^[\\b]$"}),
    # Empty enum and local $anchor
    ({"enum": []}, False),
    (False, {"enum": []}),
    ({"$defs": {"pos": {"$anchor": "pos", "type": "integer", "minimum": 1}}, "$ref": "#pos"},
     {"type": "integer", "minimum": 0}),
    # Array/object const & enum key-order invariance
    ({"const": {"a": 1, "b": [2, 3]}}, {"const": {"b": [2, 3], "a": 1}}),
    ({"const": {"a": 1, "b": 2}}, {"enum": [{"b": 2, "a": 1}, {"c": 3}]}),
    # unevaluatedProperties and unevaluatedItems with composition
    ({"const": {"a": 1, "b": "hi"}},
     {"allOf": [{"properties": {"a": {"type": "integer"}}},
                {"properties": {"b": {"type": "string"}}}],
      "unevaluatedProperties": False}),
    ({"const": {"a": 1, "extra": True}},
     {"allOf": [{"properties": {"a": {"type": "integer"}}}],
      "unevaluatedProperties": False}),
    ({"const": [1, "x", True]},
     {"prefixItems": [{"type": "integer"}],
      "allOf": [{"contains": {"type": "string"}}],
      "unevaluatedItems": {"type": "boolean"}}),
    ({"const": [1, "x", 99]},
     {"prefixItems": [{"type": "integer"}],
      "allOf": [{"contains": {"type": "string"}}],
      "unevaluatedItems": {"type": "boolean"}}),
    # In-document $id resource resolution
    ({"const": 42},
     {"$id": "https://example.com/root",
      "$defs": {"sub": {"$id": "sub.json", "type": "integer"}},
      "$ref": "sub.json"}),
    ({"const": "nope"},
     {"$id": "https://example.com/root",
      "$defs": {"sub": {"$id": "sub.json", "type": "integer"}},
      "$ref": "sub.json"}),
    # Resource root relative $id applied exactly once (no double sub/ resolution)
    ({"const": 1},
     {"$id": "https://example.com/root",
      "$defs": {
          "e": {"$id": "sub/entry", "$ref": "target"},
          "t1": {"$id": "sub/target", "const": 1},
          "t2": {"$id": "sub/sub/target", "const": 2},
      },
      "$ref": "sub/entry"}),
    ({"const": 2},
     {"$id": "https://example.com/root",
      "$defs": {
          "e": {"$id": "sub/entry", "$ref": "target"},
          "t1": {"$id": "sub/target", "const": 1},
          "t2": {"$id": "sub/sub/target", "const": 2},
      },
      "$ref": "sub/entry"}),
    # $dynamicRef / $dynamicAnchor dynamic scope
    ({"const": ["hi"]},
     {"$id": "https://example.com/root",
      "$defs": {
          "list": {
              "$id": "list",
              "type": "array",
              "items": {"$dynamicRef": "#item"},
              "$defs": {"default": {"$dynamicAnchor": "item", "type": "integer"}},
          },
          "strItem": {"$dynamicAnchor": "item", "type": "string"},
      },
      "$ref": "list"}),
    ({"const": [1]},
     {"$id": "https://example.com/root",
      "$defs": {
          "list": {
              "$id": "list",
              "type": "array",
              "items": {"$dynamicRef": "#item"},
              "$defs": {"default": {"$dynamicAnchor": "item", "type": "integer"}},
          },
          "strItem": {"$dynamicAnchor": "item", "type": "string"},
      },
      "$ref": "list"}),
    # Productive recursive $ref with finite const source (exact at instance depth)
    ({"const": {"a": {"a": {}}}},
     {"type": "object", "properties": {"a": {"$ref": "#"}}}),
    ({"const": {"a": {"a": 1}}},
     {"type": "object", "properties": {"a": {"$ref": "#"}}}),
]


def check_pairs(binary):
    with tempfile.TemporaryDirectory() as d:
        for i, (old, new) in enumerate(PAIRS):
            op, np_ = pathlib.Path(d, f"old{i}.json"), pathlib.Path(d, f"new{i}.json")
            op.write_text(json.dumps(old))
            np_.write_text(json.dumps(new))
            code, stdout, _ = run(binary, "check", "--json", str(op), str(np_))
            out = json.loads(stdout)
            label = f"pair {i} {json.dumps(old)} -> {json.dumps(new)}"
            print(f"{label}: {out['result']} (exit {code})"
                  + (f" {json.dumps(out['counterexample'])}" if "counterexample" in out else ""))
            if code != EXIT[out["result"]]:
                fail(f"{label}: exit {code} does not match {out['result']}")
            if out["result"] in ("error", "unknown"):
                fail(f"{label}: unexpected {out['result']}")
            cross_check(label, old, new, out)


def check_errors(binary):
    ex = str(EXAMPLES / "age-17.json")
    cases = [
        ((), 3),
        (("check",), 3),
        (("check", ex), 3),
        (("check", ex, ex, ex), 3),
        (("check", "--frobnicate", ex), 3),
        (("check", ex, str(EXAMPLES / "does-not-exist.json")), 3),
        (("check", str(EXAMPLES / "invalid.json"), ex), 3),
        (("--help",), 0),
        (("-h",), 0),
        (("--version",), 0),
        (("-V",), 0),
        (("check", "--help"), 0),
        (("diff", "-h"), 0),
        (("openapi", "-h"), 0),
        (("validate", "--help"), 0),
    ]
    for args, want in cases:
        code, stdout_case, _ = run(binary, *args)
        shown = [a.replace(str(ROOT) + "/", "") for a in args]
        print(f"args {shown}: exit {code}")
        if code != want:
            fail(f"args {shown}: exit {code}, expected {want}")
        if args in (("--help",), ("check", "--help"), ("openapi", "-h")):
            if "openapi compares" not in stdout_case or "(check, gate, diff, validate; no network)" not in stdout_case:
                fail(f"help output missing openapi or --registry scope: {stdout_case!r}")

    # P-02: Unknown command text & --json output
    code, stdout, stderr = run(binary, "bogus")
    if code != 3 or "error: unknown command 'bogus'" not in stderr:
        fail(f"unknown command text output: exit={code} stderr={stderr!r}")
    for unk_args in (("bogus", "--json"), ("--json", "bogus")):
        code, stdout, _ = run(binary, *unk_args)
        out = json.loads(stdout)
        if code != 3 or out.get("result") != "error" or "unknown command 'bogus'" not in out.get("message", ""):
            fail(f"unknown command --json ({unk_args}): exit={code} stdout={stdout!r}")

    # P-02: --registry --json must not consume --json as a file path
    code, stdout, _ = run(binary, "check", "--registry", "--json", ex, ex)
    out = json.loads(stdout)
    if code != 3 or out.get("result") != "error" or "--registry requires a file path" not in out.get("message", ""):
        fail(f"--registry --json error: exit={code} stdout={stdout!r}")
    code, _, stderr = run(binary, "check", "--registry", "-x", ex, ex)
    if code != 3 or "--registry requires a file path" not in stderr:
        fail(f"--registry -x error: exit={code} stderr={stderr!r}")
    code, stdout, _ = run(binary, "check", "--json", ex, str(EXAMPLES / "does-not-exist.json"))
    out = json.loads(stdout)
    if code != 3 or out["result"] != "error":
        fail("--json error output")
    code, stdout, _ = run(binary, "check", "--json", str(EXAMPLES / "unevaluated.json"), ex)
    out = json.loads(stdout)
    if code != 1 or out["result"] != "incompatible" or out.get("counterexample") != {}:
        fail(f"unevaluated.json check: {out!r}")
    with tempfile.TemporaryDirectory() as td:
        td_p = pathlib.Path(td)
        # Unsupported draft-07 array items reports unknown
        arr_items = td_p / "arr-items.json"
        arr_items.write_text(json.dumps({"items": [{"type": "string"}]}))
        code, stdout, _ = run(binary, "check", "--json", str(arr_items), ex)
        out = json.loads(stdout)
        if code != 2 or out.get("unsupported", {}).get("old") != ["#/items (draft-07 array items not supported; use prefixItems)"]:
            fail(f"unsupported keyword report: {out!r}")

        # Nonproductive cycle returns unknown even for const source and direct validate
        nonprod = td_p / "nonprod.json"
        nonprod.write_text(json.dumps({"$ref": "#"}))
        const1 = td_p / "const1.json"
        const1.write_text(json.dumps({"const": 1}))
        inst1 = td_p / "inst1.json"
        inst1.write_text("1")
        code, stdout, _ = run(binary, "check", "--json", str(const1), str(nonprod))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"nonproductive cycle check should be unknown: {stdout!r}")
        code, stdout, _ = run(binary, "validate", "--json", str(nonprod), str(inst1))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"nonproductive cycle validate should be unknown: {stdout!r}")

        # Productive cycle with NON-FINITE source MUST return unknown (never bounded unfolding)
        obj_schema = td_p / "obj.json"
        obj_schema.write_text(json.dumps({"type": "object"}))
        rec_schema = td_p / "rec.json"
        rec_schema.write_text(json.dumps({"type": "object", "properties": {"a": {"$ref": "#"}}}))
        code, stdout, _ = run(binary, "check", "--json", str(obj_schema), str(rec_schema))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"general recursive inclusion should be unknown: {stdout!r}")

        # Offline --registry resolves external URI; standalone default without --registry returns unknown
        rem_ref = td_p / "rem.json"
        rem_ref.write_text(json.dumps({"$ref": "https://example.test/int.json"}))
        reg_file = td_p / "reg.json"
        reg_file.write_text(json.dumps({"https://example.test/int.json": {"type": "integer"}}))
        code, stdout, _ = run(binary, "check", "--json", str(const1), str(rem_ref))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"standalone remote $ref without --registry should be unknown: {stdout!r}")
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_file), str(const1), str(rem_ref))
        if code != 0 or json.loads(stdout)["result"] != "compatible":
            fail(f"remote $ref with --registry check failed: {stdout!r}")
        code, stdout, _ = run(binary, "validate", "--json", "--registry", str(reg_file), str(rem_ref), str(inst1))
        if code != 0 or json.loads(stdout)["result"] != "compatible":
            fail(f"remote $ref with --registry validate failed: {stdout!r}")

        # P-02: --registry=FILE, duplicate --registry, and '--' dash-prefixed relative paths
        code, stdout, _ = run(binary, "check", "--json", f"--registry={reg_file}", str(const1), str(rem_ref))
        if code != 0 or json.loads(stdout)["result"] != "compatible":
            fail(f"--registry=FILE check failed: exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_file), "--registry", str(reg_file), str(const1), str(rem_ref))
        if code != 3 or json.loads(stdout)["result"] != "error" or "duplicate --registry option" not in json.loads(stdout)["message"]:
            fail(f"duplicate --registry should return error (3): exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "check", "--json", f"--registry={reg_file}", f"--registry={reg_file}", str(const1), str(rem_ref))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"duplicate --registry=FILE should return error (3): exit={code} {stdout!r}")
        dash_old = td_p / "-old.json"
        dash_new = td_p / "-new.json"
        dash_old.write_text('{"const":1}')
        dash_new.write_text('{"type":"integer"}')
        p_dash = subprocess.run(
            [str(pathlib.Path(binary).resolve()), "check", "--json", "--", "-old.json", "-new.json"],
            cwd=td_p, capture_output=True, text=True,
        )
        if p_dash.returncode != 0 or json.loads(p_dash.stdout)["result"] != "compatible":
            fail(f"-- separator with dash-prefixed files failed: exit={p_dash.returncode} {p_dash.stdout!r} {p_dash.stderr!r}")

        # Text output names the document that uses an unsupported feature.
        # JSON keeps the keys "old" and "new".
        reg_limit = td_p / "reg-limit.json"
        reg_limit.write_text('{"https://example.test/x":{"const":1e10001}}')
        deep_inst = td_p / "deep-inst.json"
        deep_inst.write_text("[" * 80 + "]" * 80)
        for args, side, label in [
            (("validate", str(arr_items), str(inst1)), "new", "schema"),
            (("validate", str(const1), str(deep_inst)), "old", "instance"),
            (("validate", "--registry", str(reg_limit), str(const1), str(inst1)), "old", "registry"),
            (("check", "--registry", str(reg_limit), str(const1), str(const1)), "old", "registry"),
            (("diff", "--registry", str(reg_limit), str(const1), str(const1)), "old", "registry"),
            (("check", str(arr_items), str(const1)), "old", "old"),
            (("check", str(const1), str(arr_items)), "new", "new"),
        ]:
            code, stdout, _ = run(binary, *args)
            labels = [line.split(":")[0] for line in stdout.splitlines()[1:]]
            if code != 2 or labels != [f"unsupported in {label}"] or "registry: registry" in stdout:
                fail(f"unsupported label {label}: exit={code} {stdout!r}")
            code, stdout, _ = run(binary, args[0], "--json", *args[1:])
            out = json.loads(stdout)
            out = out.get("forward", out)
            other = {"old": "new", "new": "old"}[side]
            if code != 2 or not out["unsupported"][side] or out["unsupported"][other]:
                fail(f"unsupported JSON keys for {label}: exit={code} {stdout!r}")

        # Every JSON report has the complete structure of its command, also on failure.
        missing = str(td_p / "missing.json")
        for args in [("--bad",), (ex,), (missing, ex), (ex, missing), ("--registry", missing, ex, ex)]:
            code, stdout, _ = run(binary, "diff", "--json", *args)
            out = json.loads(stdout)
            if (code != 3 or out["result"] != "error" or out["change"] != "error" or out["message"] == ""
                    or any(out[k] != {"result": "error", "message": out["message"]} for k in ("forward", "reverse"))):
                fail(f"diff --json failure structure for {args}: exit={code} {stdout!r}")
            code, stdout, _ = run(binary, "openapi", "--json", *args)
            out = json.loads(stdout)
            if (code != 3 or out["result"] != "error" or out["message"] == ""
                    or out["operationCounts"] != {"old": 0, "new": 0} or out["findings"] != []):
                fail(f"openapi --json failure structure for {args}: exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "diff", "--json", "--registry", str(reg_limit), ex, ex)
        out = json.loads(stdout)
        if (code != 2 or out["change"] != "unknown" or out["message"] != "registry exceeds resource limits"
                or out["forward"] != out["reverse"] or out["forward"]["reasonCode"] != "resource-limit"):
            fail(f"diff --json registry limit structure: exit={code} {stdout!r}")

        # Duplicate object keys are invalid input in every document
        dup = td_p / "dup.json"
        dup.write_text('{"properties":{"a":{"type":"integer","t\\u0079pe":"string"}}}')
        dup_reg = td_p / "dup-reg.json"
        dup_reg.write_text('{"https://example.test/x":{"type":"integer","type":"string"}}')
        for args in [
            ("check", dup, const1), ("check", const1, dup), ("diff", dup, const1),
            ("validate", dup, inst1), ("validate", const1, dup), ("check", "--registry", dup_reg, const1, const1),
        ]:
            code, stdout, _ = run(binary, args[0], "--json", *map(str, args[1:]))
            if code != 3 or "duplicate JSON key 'type'" not in stdout:
                fail(f"duplicate key in {args}: exit={code} {stdout!r}")

        # Unsupported Unicode category (\p{Number}) stays unknown
        unum = td_p / "unum.json"
        unum.write_text(json.dumps({"type": "string", "pattern": "^\\p{Number}+$"}))
        code, stdout, _ = run(binary, "check", "--json", str(const1), str(unum))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"unsupported \\p{{Number}} should be unknown: {stdout!r}")

        # Depth-independent invalid schema syntax checks (child & $defs) for both check and validate
        bad_items = td_p / "bad-items.json"
        bad_items.write_text(json.dumps({"items": {"type": "bad"}}))
        code, stdout, _ = run(binary, "check", "--json", str(const1), str(bad_items))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"invalid child schema at depth 0 check should be error (3): exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "validate", "--json", str(bad_items), str(inst1))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"invalid child schema at depth 0 validate should be error (3): exit={code} {stdout!r}")

        bad_defs = td_p / "bad-defs.json"
        bad_defs.write_text(json.dumps({"$defs": {"broken": {"type": "bad"}}}))
        code, stdout, _ = run(binary, "check", "--json", str(const1), str(bad_defs))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"invalid $defs child check should be error (3): exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "validate", "--json", str(bad_defs), str(inst1))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"invalid $defs child validate should be error (3): exit={code} {stdout!r}")

        # --registry pre-parse guards for extreme exponents and excessive nesting depth
        reg_exp = td_p / "reg-exp.json"
        reg_exp.write_text('{"https://example.test/x":{"const":1e10001}}')
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_exp), str(const1), str(const1))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"registry extreme exponent should be unknown (2): exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "validate", "--json", "--registry", str(reg_exp), str(const1), str(inst1))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"registry extreme exponent validate should be unknown (2): exit={code} {stdout!r}")

        reg_bad_exp = td_p / "reg-bad-exp.json"
        reg_bad_exp.write_text('{"https://example.test/x":1e10001')
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_bad_exp), str(const1), str(const1))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"malformed registry with extreme exponent should be error (3): exit={code} {stdout!r}")

        reg_deep = td_p / "reg-deep.json"
        reg_deep.write_text('{"https://example.test/x":' + '[' * 600 + ']' * 600 + '}')
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_deep), str(const1), str(const1))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"registry excessive nesting should be unknown (2): exit={code} {stdout!r}")

        # FB-02: Very deep nesting (200,000 levels) must fail closed as unknown (2) before Json.parse stack overflow
        very_deep = td_p / "very-deep.json"
        very_deep.write_text("[" * 200000 + "]" * 200000)
        code, stdout, _ = run(binary, "check", "--json", str(const1), str(very_deep))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"200k-deep schema check should be unknown (2): exit={code} {stdout!r}")
        code, stdout, _ = run(binary, "validate", "--json", str(const1), str(very_deep))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"200k-deep instance validate should be unknown (2): exit={code} {stdout!r}")
        reg_very_deep = td_p / "reg-very-deep.json"
        reg_very_deep.write_text('{"https://example.test/x":' + "[" * 200000 + "]" * 200000 + "}")
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_very_deep), str(const1), str(const1))
        if code != 2 or json.loads(stdout)["result"] != "unknown":
            fail(f"200k-deep registry check should be unknown (2): exit={code} {stdout!r}")

        # GC-06: --registry trailing '#' key normalization and duplicate/fragment key rejection
        reg_hash = td_p / "reg-hash.json"
        reg_hash.write_text(json.dumps({"https://example.test/int.json#": {"type": "integer"}}))
        code, stdout, _ = run(binary, "check", "--json", "--registry", str(reg_hash), str(const1), str(rem_ref))
        if code != 0 or json.loads(stdout)["result"] != "compatible":
            fail(f"registry trailing '#' key resolution failed: exit={code} {stdout!r}")

        for bad_reg_name, bad_reg_text in [
            ("reg-dup-norm.json", '{"https://example.test/int.json":{"type":"integer"},"https://example.test/int.json#":{"type":"integer"}}'),
            ("reg-dup-raw.json", '{"https://example.test/int.json":{"type":"integer"},"https://example.test/int.json":{"type":"string"}}'),
            ("reg-nonempty-frag.json", '{"https://example.test/int.json#sub":{"type":"integer"}}'),
        ]:
            bad_reg_p = td_p / bad_reg_name
            bad_reg_p.write_text(bad_reg_text)
            code, stdout, _ = run(binary, "check", "--json", "--registry", str(bad_reg_p), str(const1), str(rem_ref))
            if code != 3 or json.loads(stdout)["result"] != "error":
                fail(f"{bad_reg_name} should return error (3): exit={code} {stdout!r}")

        # FB-17: Non-regular files (directories) and >16 MiB inputs must return error (3)
        code, stdout, _ = run(binary, "check", "--json", str(td_p), str(const1))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f"directory input should return error (3): exit={code} {stdout!r}")

        oversized = td_p / "oversized.json"
        oversized.write_bytes(b'{"const":"' + (b"a" * (16 * 1024 * 1024)) + b'"}')
        code, stdout, _ = run(binary, "check", "--json", str(oversized), str(const1))
        if code != 3 or json.loads(stdout)["result"] != "error":
            fail(f">16 MiB input should return error (3): exit={code} {stdout!r}")
        oversized.unlink()
    code, stdout, _ = run(binary, "check", "--json", str(EXAMPLES / "unsupported-regex.json"), ex)
    out = json.loads(stdout)
    if code != 2 or out["result"] != "unknown":
        fail(f"unsupported regex report: {out!r}")


def check_dialects(binary):
    from jsonschema.validators import validator_for

    with tempfile.TemporaryDirectory() as d:
        old, new = pathlib.Path(d, "old.json"), pathlib.Path(d, "new.json")
        for fixture in json.loads((ROOT / "tests/dialects.json").read_text()):
            schema = fixture["schema"]
            new.write_text(json.dumps(schema))
            validator = validator_for(schema)(schema)
            # referencing 0.37 stops at an unanchored intermediate resource.
            # Also check the explicit target required by 2019-09 Core 8.2.4.2.2.
            resolved = fixture.get("resolvedSchema")
            explicit = validator_for(resolved)(resolved) if resolved is not None else None
            for outcome, want in (("valid", 0), ("invalid", 1)):
                for value in fixture[outcome]:
                    if explicit is not None and explicit.is_valid(value) != (want == 0):
                        fail(f"invalid explicit reference expectation: {resolved} {value}")
                    if validator.is_valid(value) != (want == 0):
                        if explicit is not None and outcome == "invalid":
                            print(f"Python accepts {value} across an anchor gap, explicit $ref rejects it")
                        else:
                            fail(f"invalid fixture expectation: {schema} {value}")
                    for command, doc in (("validate", value), ("check", {"const": value})):
                        old.write_text(json.dumps(doc))
                        paths = (new, old) if command == "validate" else (old, new)
                        code, out, err = run(binary, command, "--json", *map(str, paths))
                        if code != want:
                            fail(f"{command} {schema} {value}: expected {want}, got {code} {out} {err}")

        for key, inner in [
            ("unevaluatedProperties", {"required": ["id"], "allOf": [{"properties": {"id": True}}]}),
            ("unevaluatedItems", {"prefixItems": [{"type": "string"}]}),
        ]:
            narrow = {**inner, key: {"type": "integer"}}
            wide = {**inner, key: {"type": "number"}}
            for a, b, want in [(narrow, wide, 0), (wide, narrow, 1)]:
                old.write_text(json.dumps(a))
                new.write_text(json.dumps(b))
                code, out, _ = run(binary, "check", "--json", str(old), str(new))
                if code != want:
                    fail(f"{key} inclusion expected {want}, got {code} {out}")
                elif want:
                    w = json.loads(out)["counterexample"]
                    if not Draft202012Validator(a).is_valid(w) or Draft202012Validator(b).is_valid(w):
                        fail(f"{key} invalid witness {w}")


def check_ecma_regex(binary):
    """Cross-check ECMA-262 regex semantics directly against Node.js when available."""
    import shutil
    node = shutil.which("node")
    if not node:
        print("node not on PATH; skipping live ECMA-262 engine check")
        return
    cases = [
        (r"^\x2e$", "."),
        (r"^\x2e$", "a"),
        (r"^[\x41-\u005a]+$", "XYZ"),
        (r"^\uD83D\uDE00+$", "😀😀"),
        ("^\\s$", "\u00a0"),
        ("^\\s$", "\u3000"),
        ("^\\s$", "\ufeff"),
        ("^\\s$", "\u2028"),
        ("^\\s$", "a"),
        ("^\\S$", "\u00a0"),
        ("^\\S$", "a"),
        ("^\\v$", "\u000b"),
        ("^\\v$", "v"),
        ("^\\f$", "\u000c"),
        ("^\\f$", "f"),
        ("^[\\b]$", "\u0008"),
        ("^[\\b]$", "b"),
        ("^.$", "\u2028"),
        ("^.$", "a"),
        ("^\\p{Letter}$", "A"),
        ("^\\p{Letter}$", "π"),
        ("^\\p{Letter}$", "漢"),
        ("^\\p{Letter}$", "𐐀"),
        ("^\\p{Letter}$", "1"),
        ("^\\p{Letter}$", "_"),
        ("^\\P{Letter}$", "π"),
        ("^\\P{Letter}$", "9"),
    ]
    with tempfile.TemporaryDirectory() as d:
        op, np_ = pathlib.Path(d, "old.json"), pathlib.Path(d, "new.json")
        for pat, s in cases:
            flags = "u"
            js = subprocess.run(
                [node, "-e", "const [p, f, s] = JSON.parse(process.argv[1]); process.stdout.write(new RegExp(p, f).test(s) ? '1' : '0');",
                 json.dumps([pat, flags, s])],
                capture_output=True, text=True, check=True,
            )
            ecma_match = js.stdout == "1"
            op.write_text(json.dumps({"const": s}))
            np_.write_text(json.dumps({"type": "string", "pattern": pat}))
            code, stdout, _ = run(binary, "check", "--json", str(op), str(np_))
            want = 0 if ecma_match else 1
            if code != want:
                fail(f"ECMA-262 mismatch for pattern={pat!r} str={s!r}: node={ecma_match}, leanpact exit={code} {stdout}")
    # Full 0x0000..0x10FFFF range check of Leanpact/UnicodeLetter.lean against Node.js /^\p{Letter}$/u
    import re
    ufile = (ROOT / "Leanpact" / "UnicodeLetter.lean").read_text()
    lean_ranges = [[int(a, 16), int(b, 16)] for a, b in re.findall(r"Char\.ofNat 0x([0-9A-Fa-f]+), Char\.ofNat 0x([0-9A-Fa-f]+)", ufile)]
    js_verify = subprocess.run(
        [node, "-e", """
const leanRanges = JSON.parse(process.argv[1]);
const re = /^\\p{Letter}$/u;
let ri = 0, mismatches = 0;
for (let cp = 0; cp <= 0x10FFFF; cp++) {
  if (cp >= 0xD800 && cp <= 0xDFFF) continue;
  while (ri < leanRanges.length && leanRanges[ri][1] < cp) ri++;
  const inLean = ri < leanRanges.length && leanRanges[ri][0] <= cp && cp <= leanRanges[ri][1];
  const inNode = re.test(String.fromCodePoint(cp));
  if (inLean !== inNode) { mismatches++; break; }
}
process.stdout.write(String(mismatches));
""", json.dumps(lean_ranges)],
        capture_output=True, text=True, check=True,
    )
    if js_verify.stdout != "0":
        fail(f"UnicodeLetter.lean mismatches Node.js /^\\p{{Letter}}$/u across 0x0000..0x10FFFF")
    print(f"ECMA-262 Node.js cross-check passed ({len(cases)} cases + full 0x0000..0x10FFFF \\p{{Letter}} table)")


def main():
    binary = sys.argv[1]
    for case in json.loads((EXAMPLES / "cases.json").read_text()):
        check_case(binary, case)
    check_pairs(binary)
    check_dialects(binary)
    check_ecma_regex(binary)
    check_errors(binary)
    if failures:
        print(f"{len(failures)} failure(s)", file=sys.stderr)
        sys.exit(1)
    print("all CLI checks passed")


if __name__ == "__main__":
    main()
