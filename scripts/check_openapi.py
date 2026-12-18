#!/usr/bin/env python3
"""Black-box OpenAPI contract tests. Pass a schemafits executable as argv[1]."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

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
        assert any(f["direction"] == direction and f.get("counterexample") == expected
                   for f in result["findings"]), result
    COUNT += 1


def main():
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
    check(a, a, "unknown")
    a = doc()
    a["security"] = [{"oauth": []}]
    check(a, a, "unknown")
    a = doc()
    a["paths"]["/pets"]["post"]["responses"]["default"] = {"description": "other"}
    check(a, a, "unknown")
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
    print(f"OpenAPI contract tests: {COUNT} passed")


if __name__ == "__main__":
    main()
