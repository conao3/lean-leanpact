// Compare the Wasm engine with native Lean on the same requests, byte for byte.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const { default: create } = await import(pathToFileURL(resolve(process.argv[2])));
const engine = await create();
const age = (minimum) => JSON.stringify({ type: "object", properties: { age: { type: "integer", minimum } }, required: ["age"] });
const schemas = [
  "true", "false", "{}", "{", "",
  age(17), age(18),
  '{"const":9007199254740993123456789}',
  '{"enum":[0,1,"二",null]}',
  '{"type":"integer","exclusiveMinimum":0}', '{"type":"integer","minimum":1}',
  '{"type":"number","exclusiveMinimum":0,"exclusiveMaximum":0.01}',
  '{"type":"string","minLength":2}', '{"type":"string","pattern":"^ab"}', '{"type":"string","pattern":"(?=abc)"}',
  '{"properties":{"budget x":{"custom":1}}}', '{"resource boundary":1}',
  '{"pattern":"a{65}"}', '{"patternProperties":{"((a{10}){10}){10}":true}}',
  '{"type":"array","items":{"type":"boolean"}}',
  '{"type":"object","additionalProperties":false}',
  '{"type":"object","properties":{"nickname":{"type":"string"}}}',
  '{"$ref":"#/$defs/node","$defs":{"node":{"type":"object","properties":{"next":{"$ref":"#/$defs/node"}}}}}',
];
const requests = schemas.flatMap((a) => schemas.map((b) => JSON.stringify([a, b])));
const example = (name) => readFileSync(`examples/${name}`, "utf8");
for (const pair of JSON.parse(example("cases.json"))) {
  requests.push(JSON.stringify([example(pair.old), example(pair.new)]));
}
for (const { schema, valid, invalid } of JSON.parse(readFileSync("tests/dialects.json", "utf8"))) {
  for (const value of [...valid, ...invalid]) {
    requests.push(JSON.stringify([JSON.stringify({ const: value }), JSON.stringify(schema)]));
  }
}
requests.push("not json", "[]");
const expected = JSON.parse(
  execFileSync("lake", ["env", "lean", "--run", "site/engine/Bridge.lean", ...requests], { encoding: "utf8", maxBuffer: 1 << 26 }),
);
assert.equal(expected.length, requests.length);
requests.forEach((request, i) => {
  assert.equal(engine.ccall("diff", "string", ["string"], [request]), expected[i], request);
});
console.log(`${requests.length} comparisons match native Lean byte for byte`);
