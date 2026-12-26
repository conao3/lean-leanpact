#!/usr/bin/env python3
"""Black-box OpenAPI contract tests. Pass a leanpact executable as argv[1]."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from jsonschema import Draft4Validator, Draft202012Validator

BIN = Path(sys.argv[1]).resolve()
HERE = Path(__file__).resolve().parents[1]
COUNT = 0


def doc(request=None, response=None):
    op = {"responses": {"200": {"description": "ok"}}}
    if request is not None:
        op["requestBody"] = {"content": {"application/json": {"schema": request}}}
    if response is not None:
        op["responses"]["200"]["content"] = {"application/json": {"schema": response}}
    return {"openapi": "3.1.0", "info": {"title": "Example", "version": "1.0"},
            "paths": {"/pets": {"post": op}}}


def json_equal(a, b):
    if isinstance(a, dict):
        return isinstance(b, dict) and a.keys() == b.keys() and all(json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return isinstance(b, list) and len(a) == len(b) and all(json_equal(x, y) for x, y in zip(a, b))
    return isinstance(a, bool) == isinstance(b, bool) and a == b


def check(old, new, status, witness=None, counts=None):
    global COUNT
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for name, obj in [("old", old), ("new", new)]:
            path = Path(tmp) / name
            path.write_text(obj if isinstance(obj, str) else json.dumps(obj), encoding="utf-8")
            paths.append(path)
        r = subprocess.run([BIN, "openapi", "--json", *paths], text=True,
                           capture_output=True, timeout=30, check=False)
    result = json.loads(r.stdout)
    assert (result["result"], r.returncode) == (status, ["compatible", "incompatible", "unknown", "error"].index(status)), (result, r.stderr)
    if counts:
        assert result["operationCounts"] == {"old": counts[0], "new": counts[1]}, result
    if witness:
        direction, expected = witness
        assert any(f["direction"] == direction and "counterexample" in f and json_equal(f["counterexample"], expected)
                   for f in result["findings"]), result
    COUNT += 1
    return result


def legacy(request=None, response=None):
    d = doc(request, response)
    d["openapi"] = "3.0.3"
    return d


def check_legacy():
    string = {"type": "string"}
    opt = {**string, "nullable": True}
    nullable = {"type": ["null", "string"]}
    check(legacy(opt), doc(nullable), "compatible")
    check(doc({**string, "example": "cat", "externalDocs": {"url": "https://example.org/"}}),
          legacy(string), "compatible")
    check(doc(nullable), legacy(opt), "compatible")
    check(legacy(opt), legacy(string), "incompatible", ("request", None))
    check(legacy(response=string), legacy(response=opt), "incompatible", ("response", None))
    check(legacy({**opt, "enum": ["cat"]}), doc(string), "compatible")
    check(legacy({**opt, "enum": ["cat", None]}), doc(string), "incompatible", ("request", None))
    check(legacy({"nullable": True, "allOf": [string]}), doc(string), "compatible")
    check(legacy({"type": "array", "items": opt}), doc({"type": "array", "items": string}),
          "incompatible", ("request", [None]))
    obj = {"type": "object", "properties": {"name": opt}, "additionalProperties": False}
    check(legacy(obj), doc({**obj, "properties": {"name": string}}),
          "incompatible", ("request", {"name": None}))
    for bound, exclusive in (("minimum", "exclusiveMinimum"), ("maximum", "exclusiveMaximum")):
        inclusive = {"type": "number", bound: 5, exclusive: False}
        strict = {**inclusive, exclusive: True}
        r = check(legacy(inclusive), legacy(strict), "incompatible", ("request", 5))
        w = r["findings"][0]["counterexample"]
        assert Draft4Validator(inclusive).is_valid(w) and not Draft4Validator(strict).is_valid(w)
        check(legacy(strict), doc({"type": "number", exclusive: 5}), "compatible")
        check(legacy({exclusive: True}), legacy(), "error")
        check(legacy({exclusive: 5, bound: 1}), legacy(), "error")
    ref = {"$ref": "#/components/schemas/Name", "nullable": True, "type": "integer"}
    source = legacy(ref)
    source["components"] = {"schemas": {"Name": string}}
    # Reference Object siblings in 3.0 have no effect. In 3.1 schema siblings apply.
    check(source, doc(string), "compatible")
    check(doc(string), source, "compatible")
    source["openapi"] = "3.1.0"
    del ref["nullable"]
    check(doc(string), source, "incompatible")
    check(legacy({"type": "null"}), doc(), "error")
    check(legacy({"type": ["string", "null"]}), doc(), "error")
    check(legacy({"type": "array"}), doc(), "error")
    check(legacy({"type": "string", "nullable": 1}), doc(), "error")
    check(legacy({"const": "cat"}), doc(), "unknown")
    check(legacy({"type": "object", "readOnly": True}), doc(), "unknown")
    check(legacy({"$ref": "external.json"}), doc(), "unknown")
    check(doc(opt), legacy(), "unknown")
    check({**legacy(), "jsonSchemaDialect": "https://json-schema.org/draft/2020-12/schema"},
          legacy(), "unknown")
    check({**legacy(), "openapi": "3.2.0"}, legacy(), "unknown")


def response_doc(rules):
    d = doc()
    d["paths"]["/pets"]["post"]["responses"] = {
        selector: {"description": "response", "content": {"application/json": {
            "schema": {"type": "integer", "minimum": limit}}}}
        for selector, limit in rules.items()}
    return d


def selected(rules, status):
    for key in (str(status), str(status // 100) + "XX", "default"):
        if key in rules:
            return key
    return None


def check_selectors():
    # Independent dispatch over every HTTP code. A pair of selectors must
    # produce exactly one finding, even when it covers hundreds of codes.
    scenarios = [
        ({"default": 0}, {"200": 0, "404": 1}),
        ({"2XX": 0, "200": 2}, {"2XX": 1}),
        ({"2XX": 0, "200": 2}, {"2XX": 1, "200": 2}),
        ({"2XX": 3, "default": 2}, {"default": 1, "200": 4}),
        ({"200": 1}, {"2XX": 1}),
        ({"1XX": 2, "5XX": 2}, {"100": 0, "599": 0}),
        ({"default": 0}, {"1XX": 1, "2XX": 1, "3XX": 1, "4XX": 1, "5XX": 1}),
        ({"default": 3, "2XX": 1, "201": 4}, {"default": 2, "2XX": 2, "202": 1}),
        # The looser range is fully shadowed by the exact declarations.
        ({"2XX": 1}, {"2XX": 0, **{str(i): 1 for i in range(200, 300)}}),
    ]
    for old, new in scenarios:
        expected = set()
        for status in range(100, 600):
            a, b = selected(old, status), selected(new, status)
            if b and (a is None or new[b] < old[a]):
                expected.add((a, b))
        r = check(response_doc(old), response_doc(new), "incompatible" if expected else "compatible")
        emitted = []
        for f in r["findings"]:
            code = f["statusCode"]
            assert 100 <= code <= 599 and f["direction"] == "response", f
            a, b = f["oldSelector"], f["newSelector"]
            assert (a, b) == (selected(old, code), selected(new, code)), f
            assert f["location"].startswith("responses/" + b), f
            if a is not None:
                w = f["counterexample"]
                assert Draft202012Validator({"type": "integer", "minimum": new[b]}).is_valid(w)
                assert not Draft202012Validator({"type": "integer", "minimum": old[a]}).is_valid(w)
            else:
                assert "counterexample" not in f
            emitted.append((a, b))
        assert len(emitted) == len(expected) and set(emitted) == expected, (old, new, r)
    for invalid in ("6XX", "2xx", "20X", "099", "600", "Default"):
        check(response_doc({invalid: 1}), doc(), "unknown")


def check_yaml():
    old = (HERE / "examples/openapi/nullable-30.yaml").read_text()
    new = (HERE / "examples/openapi/nullable-31.yaml").read_text()
    check(old, new, "incompatible", ("request", None))
    check(old.replace("'1.0'", "1.2.3"), new, "incompatible", ("request", None))
    check(old, old, "compatible")
    check(old.replace("nullable: true", "nullable: false"), new, "compatible")
    typed = "{type: object, properties: {name: {type: string}}, required: [name]}"
    equivalent = {"type": "object", "properties": {"name": {"type": "string"}}, "required": ["name"]}
    control = doc(equivalent)
    control["paths"]["/pets"]["post"]["requestBody"]["required"] = True
    control["paths"]["/pets"]["post"]["responses"] = {
        "201": {"description": "ok"}, "400": {"description": "error"}}
    check(new.replace("{type: string}", typed), control, "compatible")
    quoted = """{type: string, enum: ['a, b', "d: e", 'it''s #fine', 'x]y']}"""
    check(new.replace("{type: string}", quoted), new, "compatible")
    # No silent key collapse, malformed maps, YAML aliases or indentation tricks.
    for flow in ('{type: string, "type": number}', r'{type: string, "t\u0079pe": number}',
                 "{type:string}", "{type: string, enum: [a, b}}", "{type: string,, enum: [1]}",
                 "{type: *kind}", "{type: &kind string}", "{type: 'string}", "{type: string, <<: *schema}"):
        check(new.replace("{type: string}", flow), new, "unknown")

    # GC-01: Extreme exponent in YAML after a comment containing '"' must return unknown quickly,
    # while hex-like comments and quoted strings looking like exponents must pass.
    yaml_dos = (
        '# "\n'
        "openapi: 3.1.0\n"
        "info:\n"
        "  title: DoS\n"
        "  version: '1.0'\n"
        "paths:\n"
        "  /pets:\n"
        "    post:\n"
        "      requestBody:\n"
        "        content:\n"
        "          application/json:\n"
        "            schema:\n"
        "              type: number\n"
        "              minimum: 1e100000\n"
        "      responses:\n"
        "        '200':\n"
        "          description: ok\n"
    )
    r_dos = check(yaml_dos, new, "unknown")
    assert "exponent exceeds limit" in r_dos["message"], r_dos

    yaml_safe_exp = (
        "# commit 1e99999\n"
        "openapi: 3.1.0\n"
        "info:\n"
        "  title: '1e99999'\n"
        "  version: '1.0'\n"
        "paths:\n"
        "  /v1/items/1e99999:\n"
        "    get:\n"
        "      responses:\n"
        "        '200':\n"
        "          description: ok\n"
    )
    check(yaml_safe_exp, yaml_safe_exp, "compatible")

    # GC-05: Quoted mapping keys containing ':' and quoted sequence items containing ': ' or trailing ':'.
    yaml_quoted_colon = (
        "openapi: 3.1.0\n"
        "info:\n"
        "  title: QuotedColon\n"
        "  version: '1.0'\n"
        "paths:\n"
        '  "/pets:cancel":\n'
        "    post:\n"
        "      requestBody:\n"
        "        content:\n"
        "          application/json:\n"
        "            schema:\n"
        "              type: string\n"
        "              enum:\n"
        '                - "status: active"\n'
        "                - 'note:'\n"
        "      responses:\n"
        "        '200':\n"
        "          description: ok\n"
    )
    json_quoted_colon = {
        "openapi": "3.1.0",
        "info": {"title": "QuotedColon", "version": "1.0"},
        "paths": {
            "/pets:cancel": {
                "post": {
                    "requestBody": {
                        "content": {
                            "application/json": {
                                "schema": {
                                    "type": "string",
                                    "enum": ["status: active", "note:"],
                                }
                            }
                        }
                    },
                    "responses": {"200": {"description": "ok"}},
                }
            }
        },
    }
    check(yaml_quoted_colon, json_quoted_colon, "compatible")
    check(json_quoted_colon, yaml_quoted_colon, "compatible")

    # GC-10: Root-level Flow YAML and JSON nesting depth limit (> 128 levels -> unknown, exit 2).
    flow_root = "{openapi: 3.1.0, info: {title: T, version: '1.0'}, paths: {}}"
    empty_json = {"openapi": "3.1.0", "info": {"title": "T", "version": "1.0"}, "paths": {}}
    check(flow_root, empty_json, "compatible")
    check(empty_json, flow_root, "compatible")
    deep_json = '{"a":' * 140 + "1" + "}" * 140
    check(deep_json, empty_json, "unknown")

    # FB-25: Self-referential $ref, mutually recursive $ref, and deeply nested YAML termination.
    self_ref = doc({"$ref": "#/components/schemas/Node"})
    self_ref["components"] = {
        "schemas": {
            "Node": {
                "type": "object",
                "properties": {"next": {"$ref": "#/components/schemas/Node"}},
            }
        }
    }
    check(self_ref, doc({"type": "object"}), "unknown")

    mutual_ref = doc({"$ref": "#/components/schemas/Even"})
    mutual_ref["components"] = {
        "schemas": {
            "Even": {"type": "object", "properties": {"odd": {"$ref": "#/components/schemas/Odd"}}},
            "Odd": {"type": "object", "properties": {"even": {"$ref": "#/components/schemas/Even"}}},
        }
    }
    check(mutual_ref, doc({"type": "object"}), "unknown")

    deep_yaml_lines = ["openapi: 3.1.0", "info:", "  title: Deep", "  version: '1.0'", "paths:"]
    for idx in range(110):
        deep_yaml_lines.append("  " * (idx + 1) + f"k{idx}:")
    deep_yaml_lines.append("  " * 111 + "leaf: 1")
    check("\n".join(deep_yaml_lines) + "\n", empty_json, "unknown")


def with_extensions(node):
    """Add an x- field to every object where OpenAPI permits specification extensions."""
    names = ("properties", "schemas", "parameters", "requestBodies", "responses", "content")
    def visit(value, parent):
        if isinstance(value, list):
            return [visit(v, None) for v in value]
        if not isinstance(value, dict):
            return value
        out = {k: visit(v, k) for k, v in value.items()}
        # Keys of these maps are names, except for the Responses Object of an operation.
        if parent not in names or (parent == "responses" and any(k[0].isdigit() for k in value)):
            out["x-vendor"] = {"note": [1, None]}
        return out
    return visit(node, None)


def check_extensions():
    pos, zero = ({"type": "integer", "minimum": x} for x in (1, 0))
    for version in ("3.0.3", "3.1.0"):
        def contract(value):
            d = doc({"type": "object", "properties": {"n": value, "r": {"$ref": "#/components/schemas/N"}}}, value)
            d["openapi"] = version
            d["components"] = {"schemas": {"N": value}}
            d["paths"]["/pets"]["parameters"] = [
                {"in": "query", "name": "q", "required": True, "schema": value}]
            return d
        plain, extended = contract(zero), with_extensions(contract(zero))
        assert "x-vendor" in extended["paths"] and "x-vendor" in extended["paths"]["/pets"]["post"]["responses"]
        check(plain, extended, "compatible", counts=(1, 1))
        check(extended, plain, "compatible", counts=(1, 1))
        check(extended, with_extensions(contract(pos)), "incompatible")
        # A property or a component may itself be named x-something.
        named = contract(zero)
        named["components"]["schemas"]["x-n"] = pos
        named["paths"]["/pets"]["post"]["requestBody"]["content"]["application/json"]["schema"] = {
            "type": "object", "properties": {"x-n": {"$ref": "#/components/schemas/x-n"}}}
        loose = copy.deepcopy(named)
        loose["components"]["schemas"]["x-n"] = zero
        check(loose, named, "incompatible", ("request", {"x-n": 0}))
        only_extensions = contract(zero)
        only_extensions["paths"]["/pets"]["post"]["responses"] = {"x-vendor": 1}
        check(only_extensions, plain, "error")
        unknown_field = contract(zero)
        unknown_field["paths"]["/pets"]["post"]["y-vendor"] = 1
        check(unknown_field, plain, "unknown")


def main():
    assert json_equal({"values": [0, True]}, {"values": [0.0, True]})
    assert not json_equal(False, 0)
    assert not json_equal({"values": [True]}, {"values": [1]})
    pos, zero = ({"type": "integer", "minimum": x} for x in (1, 0))
    check(doc(pos, zero), doc(zero, pos), "compatible", counts=(1, 1))
    check(doc(zero), doc(pos), "incompatible", ("request", 0))
    check(doc(response=pos), doc(response=zero), "incompatible", ("response", 0))
    base = doc()
    added = copy.deepcopy(base)
    added["paths"]["/version"] = {"get": {"responses": {"200": {"description": "ok"}}}}
    check(base, added, "compatible", counts=(1, 2))
    check(added, base, "incompatible", counts=(2, 1))
    a = doc()
    a["paths"]["/pets"]["post"]["responses"]["400"] = {"description": "bad"}
    check(base, a, "incompatible")
    check(a, base, "compatible")
    param = {"in": "query", "name": "age", "required": False, "schema": zero}
    a = doc()
    a["paths"]["/pets"]["parameters"] = [param]
    b = copy.deepcopy(a)
    b["paths"]["/pets"]["post"]["parameters"] = [{**param, "schema": pos}]
    check(a, b, "incompatible", ("request", 0))
    b["paths"]["/pets"]["post"]["parameters"] = [{**param, "required": True}]
    check(a, b, "incompatible")
    check(b, a, "compatible")
    a = doc({"$ref": "#/components/schemas/Value", "maximum": 3})
    a["components"] = {"schemas": {"Value": pos}}
    check(a, doc({"type": "integer", "minimum": 1}), "compatible")
    check(a, doc({"maximum": 2}), "incompatible", ("request", 3))
    check(doc({"$ref": "other.json"}), doc(), "unknown")
    check(doc({"type": "string", "writeOnly": True}), doc(), "unknown")
    a = doc()
    a["openapi"] = "3.0.3"
    check(a, a, "compatible")
    a = doc()
    a["security"] = [{"oauth": []}]
    check(a, a, "unknown")
    a = doc()
    a["paths"]["/pets"]["post"]["responses"]["default"] = {"description": "other"}
    check(a, a, "compatible")
    check('{"openapi":', base, "error")
    check(base, {"openapi": "3.1.0"}, "error")
    check("openapi: &version 3.1.0", base, "unknown")
    check("openapi: 3.1.0\nopenapi: 3.1.0", base, "unknown")
    old = (HERE / "examples/openapi/pets-old.yaml").read_text()
    new = (HERE / "examples/openapi/pets-new.json").read_text()
    check(old, new, "incompatible", ("request", 0))
    check(old, old, "compatible")
    check('{"openapi":"3.0.3","openapi":"3.1.0","info":{"title":"Pets","version":"v1"},"paths":{}}', base, "error")
    check(old.replace("minimum: 0", 'minimum: +1'), old, "unknown")
    check(old.replace("type: integer", 'type: {"x": 1, "x": 2}'), old, "unknown")
    a, b = doc(pos), doc(pos)
    rb = b["paths"]["/pets"]["post"]["requestBody"]
    rb["required"] = True
    check(a, b, "incompatible")
    check(b, a, "compatible")
    del rb["required"]
    rb["content"]["application/vnd.api+json"] = rb["content"].pop("application/json")
    check(a, b, "incompatible")
    x = doc(response=pos)
    x["paths"]["/pets"]["post"]["responses"]["200"]["content"]["application/vnd.api+json"] = {"schema": pos}
    check(doc(response=pos), x, "incompatible")
    check(x, doc(response=pos), "compatible")
    language = {"enum": ["long separator", "x", 10]}
    empty = {"enum": ["x"]}
    # The finite domain is the OLD request schema or the NEW response schema.
    # Rejecting the long string first must not prevent a smaller numeric witness.
    for source, target, direction in [
        (doc(language), doc(empty), "request"),
        (doc(response=empty), doc(response=language), "response"),
    ]:
        result = check(source, target, "incompatible", (direction, 10))
        assert result["findings"][0]["minimality"] == {
            "proven": True, "metric": "witnessCost", "cost": 5}, result
    check_legacy()
    check_selectors()
    check_yaml()
    check_extensions()
    print(f"OpenAPI contract tests: {COUNT} passed")


if __name__ == "__main__":
    main()
