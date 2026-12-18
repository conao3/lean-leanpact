import SchemaFits

open SchemaFits SchemaFits.Cli

/-- One test: old schema, new schema, expected status, expected counterexample. -/
structure Case where
  name : String
  old : String
  new : String
  status : Status
  witness : Option String := none

def ageOld : String :=
  "{\"type\":\"object\",\"properties\":{\"age\":{\"type\":\"integer\",\"minimum\":17}},\"required\":[\"age\"]}"
def ageNew : String :=
  "{\"type\":\"object\",\"properties\":{\"age\":{\"type\":\"integer\",\"minimum\":18}},\"required\":[\"age\"]}"

def cases : List Case := [
  { name := "age minimum raised", old := ageOld, new := ageNew, status := .incompatible,
    witness := some "{\"age\":17}" },
  { name := "age minimum lowered", old := ageNew, new := ageOld, status := .compatible },
  { name := "identical", old := ageOld, new := ageOld, status := .compatible },
  { name := "newly required",
    old := "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}",
    new := "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"required\":[\"a\"]}",
    status := .incompatible, witness := some "{}" },
  { name := "requirement dropped",
    old := "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"required\":[\"a\"]}",
    new := "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}",
    status := .compatible },
  { name := "integer widened to number", old := "{\"type\":\"integer\"}",
    new := "{\"type\":\"number\"}", status := .compatible },
  { name := "number narrowed to integer", old := "{\"type\":\"number\"}",
    new := "{\"type\":\"integer\"}", status := .incompatible, witness := some "0.1" },
  { name := "null dropped", old := "{\"type\":[\"string\",\"null\"]}",
    new := "{\"type\":\"string\"}", status := .incompatible, witness := some "null" },
  { name := "exclusive maximum", old := "{\"type\":\"number\",\"maximum\":10}",
    new := "{\"type\":\"number\",\"exclusiveMaximum\":10}", status := .incompatible,
    witness := some "10" },
  { name := "exclusive to inclusive", old := "{\"type\":\"number\",\"exclusiveMaximum\":10}",
    new := "{\"type\":\"number\",\"maximum\":10}", status := .compatible },
  { name := "decimal bound", old := "{\"type\":\"number\",\"minimum\":0.25}",
    new := "{\"type\":\"number\",\"minimum\":0.3}", status := .incompatible,
    witness := some "0.25" },
  { name := "enum shrunk", old := "{\"enum\":[\"a\",\"b\",\"c\"]}",
    new := "{\"enum\":[\"a\",\"b\"]}", status := .incompatible, witness := some "\"c\"" },
  { name := "enum into type", old := "{\"enum\":[1,2,3]}",
    new := "{\"type\":\"integer\",\"minimum\":1}", status := .compatible },
  { name := "const into enum", old := "{\"const\":\"x\"}",
    new := "{\"enum\":[\"x\",\"y\"]}", status := .compatible },
  { name := "maxLength reduced", old := "{\"type\":\"string\",\"maxLength\":5}",
    new := "{\"type\":\"string\",\"maxLength\":3}", status := .incompatible,
    witness := some "\"aaaaa\"" },
  { name := "minItems raised", old := "{\"type\":\"array\"}",
    new := "{\"type\":\"array\",\"minItems\":1}", status := .incompatible,
    witness := some "[]" },
  { name := "additional properties closed", old := "{\"type\":\"object\"}",
    new := "{\"type\":\"object\",\"additionalProperties\":false}", status := .incompatible,
    witness := some "{\"extra\":null}" },
  { name := "additional properties opened",
    old := "{\"type\":\"object\",\"additionalProperties\":false}",
    new := "{\"type\":\"object\"}", status := .compatible },
  { name := "new property type on open object", old := "{\"type\":\"object\"}",
    new := "{\"type\":\"object\",\"properties\":{\"id\":{\"type\":\"string\"}}}",
    status := .incompatible, witness := some "{\"id\":null}" },
  { name := "false accepts nothing", old := "false", new := "{\"type\":\"string\"}",
    status := .compatible },
  { name := "true into string", old := "true", new := "{\"type\":\"string\"}",
    status := .incompatible, witness := some "null" },
  { name := "annotations ignored",
    old := "{\"$schema\":\"https://json-schema.org/draft/2020-12/schema\",\"title\":\"T\",\"type\":\"string\"}",
    new := "{\"description\":\"d\",\"x-owner\":\"me\"}", status := .compatible },
  { name := "unsupported keyword", old := "{\"type\":\"string\",\"pattern\":\"^a\"}",
    new := "{\"type\":\"string\"}", status := .unknown },
  { name := "nested properties unsupported",
    old := "{\"properties\":{\"a\":{\"properties\":{\"b\":true}}}}", new := "true",
    status := .unknown },
  { name := "other draft unsupported",
    old := "{\"$schema\":\"http://json-schema.org/draft-07/schema#\"}", new := "true",
    status := .unknown },
  { name := "integer exclusiveMinimum 0 implies minimum 1",
    old := "{\"type\":\"integer\",\"exclusiveMinimum\":0}",
    new := "{\"type\":\"integer\",\"minimum\":1}", status := .compatible },
  { name := "integer minimum 1 implies exclusiveMinimum 0",
    old := "{\"type\":\"integer\",\"minimum\":1}",
    new := "{\"type\":\"integer\",\"exclusiveMinimum\":0}", status := .compatible },
  { name := "integer fractional bounds rounded",
    old := "{\"type\":\"integer\",\"minimum\":1.2,\"maximum\":3.9}",
    new := "{\"type\":\"integer\",\"minimum\":2,\"maximum\":3}", status := .compatible },
  { name := "integer empty interval implies false",
    old := "{\"type\":\"integer\",\"exclusiveMinimum\":0,\"exclusiveMaximum\":1}",
    new := "false", status := .compatible },
  { name := "tiny open decimal interval witness",
    old := "{\"type\":\"number\",\"exclusiveMinimum\":0,\"exclusiveMaximum\":0.01}",
    new := "false", status := .incompatible, witness := some "0.001" },
  { name := "tiny open decimal interval strictly inside",
    old := "{\"type\":\"number\",\"exclusiveMinimum\":0.1,\"exclusiveMaximum\":0.1001}",
    new := "false", status := .incompatible, witness := some "0.10001" },
  { name := "impossible string length implies false",
    old := "{\"type\":\"string\",\"minLength\":5,\"maxLength\":3}",
    new := "false", status := .compatible },
  { name := "impossible array length implies false",
    old := "{\"type\":\"array\",\"minItems\":2,\"maxItems\":1}",
    new := "false", status := .compatible },
  { name := "impossible required property implies false",
    old := "{\"type\":\"object\",\"properties\":{\"a\":false},\"required\":[\"a\"]}",
    new := "false", status := .compatible },
  { name := "impossible optional property still allows empty object",
    old := "{\"type\":\"object\",\"properties\":{\"a\":false}}",
    new := "false", status := .incompatible, witness := some "{}" },
  { name := "bool enum covers boolean type",
    old := "{\"type\":\"boolean\"}",
    new := "{\"enum\":[true,false]}", status := .compatible },
  { name := "null enum covers null type",
    old := "{\"type\":\"null\"}",
    new := "{\"const\":null}", status := .compatible },
  { name := "bounded integer range covered by enum",
    old := "{\"type\":\"integer\",\"minimum\":1,\"maximum\":3}",
    new := "{\"enum\":[1,2,3]}", status := .compatible },
  { name := "bounded integer range missing value from enum",
    old := "{\"type\":\"integer\",\"minimum\":1,\"maximum\":3}",
    new := "{\"enum\":[1,3]}", status := .incompatible, witness := some "2" },
  { name := "empty string covered by const empty string",
    old := "{\"type\":\"string\",\"maxLength\":0}",
    new := "{\"const\":\"\"}", status := .compatible },
  { name := "closed object with typed properties widened",
    old := "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"integer\",\"exclusiveMinimum\":0}},\"additionalProperties\":false}",
    new := "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"integer\",\"minimum\":1}},\"additionalProperties\":false}",
    status := .compatible },
  { name := "fresh key avoids extra",
    old := "{\"type\":\"object\",\"properties\":{\"extra\":{\"type\":\"string\"}}}",
    new := "{\"type\":\"object\",\"properties\":{\"extra\":{\"type\":\"string\"}},\"additionalProperties\":false}",
    status := .incompatible },
  { name := "invalid JSON", old := "{", new := "true", status := .error },
  { name := "invalid type name", old := "{\"type\":\"int\"}", new := "true", status := .error },
  { name := "invalid minimum", old := "true", new := "{\"minimum\":\"1\"}", status := .error },
  { name := "negative minLength", old := "true", new := "{\"minLength\":-1}",
    status := .error },
  { name := "schema not object", old := "[]", new := "true", status := .error },
  { name := "duplicate type entry", old := "{\"type\":[\"string\",\"string\"]}",
    new := "true", status := .error },
  { name := "duplicate required entry",
    old := "{\"type\":\"object\",\"required\":[\"a\",\"a\"]}", new := "true",
    status := .error }
]

def runCase (c : Case) : IO Bool := do
  let o := runCheck c.old c.new
  let got := o.counterexample.map (·.compress)
  if o.status == c.status && (c.witness.isNone || got == c.witness) then
    pure true
  else
    IO.eprintln s!"FAIL {c.name}: got {o.status.name} {got}, expected {c.status.name} {c.witness}"
    pure false

def main : IO UInt32 := do
  let mut failed := 0
  for c in cases do
    unless ← runCase c do failed := failed + 1
  IO.println s!"{cases.length - failed}/{cases.length} cases passed"
  pure (if failed = 0 then 0 else 1)
