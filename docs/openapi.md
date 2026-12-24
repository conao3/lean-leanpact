# OpenAPI compatibility

`leanpact openapi [--json] OLD NEW` compares the declared JSON inputs and outputs of OpenAPI **3.0.x** and **3.1.x** operations offline. Each document can use its own version and format.

## Try two changes

```console
$ leanpact openapi examples/openapi/nullable-30.yaml examples/openapi/nullable-31.yaml
incompatible: OpenAPI JSON contract comparison (1 old operations, 1 new)
POST /pets requestBody/content/application/json [request]: incompatible: old request allowed, new request rejected
counterexample: null
```

The old endpoint accepts a string or JSON `null`. The new endpoint requires a string. The body is required on both sides, so sending `null` differs from omitting the body.

```sh
leanpact openapi --json examples/openapi/pets-old.yaml examples/openapi/pets-new.json
```

Here the new minimum for the `limit` query parameter rejects the old value `0`.

## How to interpret findings

| Boundary | Inclusion | Example of a breaking change |
| --- | --- | --- |
| Request parameter or body | Old ⊆ new | A client sends a value the new server refuses. |
| Response body | New ⊆ old | The new server returns a value an existing client cannot read. |

Paths and HTTP methods identify operations. Removing an operation breaks the documented surface. Adding one is allowed. Path-level parameters are inherited unless overridden at operation level by location and name. Header parameter names are compared case-insensitively. Adding a required parameter or making a parameter or body required breaks compatibility. A newly documented optional parameter, an omitted parameter or a change in serialization can yield `unknown`.

Old request media types must remain available. New response media types must fit the old contract. An entry without a schema accepts any JSON value. Content types must be explicit lowercase `application/json` or `application/` subtypes ending in `+json`.

### Response selection

For each HTTP code from 100 through 599 the checker selects the exact code, then its class (`1XX` through `5XX`), then `default`, in that order. A code the new server no longer declares cannot introduce a new output. A new status without a matching old declaration breaks compatibility.

For example, suppose the old server declares `200` with minimum 2 and `2XX` with minimum 0. The new server declares only `2XX` with minimum 1. The new contract allows the response `1` for HTTP 200, which breaks the old explicit `200` rule. The other success statuses remain compatible.

Each effective pair of old and new selectors is compared once. A response finding carries a representative numeric `statusCode`, a `newSelector` and an `oldSelector` (null when absent). Its `location` names the new declaration. See the Responses Object in [OpenAPI 3.0.4](https://spec.openapis.org/oas/v3.0.4.html#responses-object) and [OpenAPI 3.1.1](https://spec.openapis.org/oas/v3.1.1.html#responses-object).

### Document versions

- In [OpenAPI 3.0](https://spec.openapis.org/oas/v3.0.4.html#schema-object), `nullable: true` adds null to a type declared on the same Schema Object. Constraints such as `enum` and `allOf` can still exclude null. Boolean `exclusiveMinimum` and `exclusiveMaximum` modify their matching numeric bounds. A local [Reference Object](https://spec.openapis.org/oas/v3.0.4.html#reference-object) replaces its siblings. Arrays require `items`. The supported subset covers ordinary scalar bounds, object and array constraints, and `allOf`, `oneOf`, `anyOf` and `not`.
- In [OpenAPI 3.1](https://spec.openapis.org/oas/v3.1.1.html#schema-object), use a type union such as `type: [string, "null"]` and numeric exclusive bounds. Validation siblings of a schema reference apply alongside the referenced schema. The checker conservatively reports `unknown` for a sibling `unevaluatedProperties` or `unevaluatedItems` whose evaluation depends on annotations from the reference.

### Specification extensions

Fields whose names start with `x-` are ignored wherever OpenAPI 3.0 or 3.1 allows [specification extensions](https://spec.openapis.org/oas/v3.1.1.html#specification-extensions), including Schema Objects, the Paths Object and the Responses Object. They carry vendor metadata, so a constraint expressed only in an extension such as `x-nullable` has no effect on the verdict. Property, component and parameter names may start with `x-` and are compared like any other name. Any other unsupported field yields `unknown`.

## Proofs and limits

The executable uses `Leanpact.apiDirectedCheck`. In [OpenApi.lean](../Leanpact/OpenApi.lean), `apiRequestCompatible` and `apiResponseCompatible` prove the inclusion direction for parsed schemas. `apiRequestWitness` and `apiResponseWitness` prove which schema accepts and which rejects a breaking value. `apiResponseCases_iff` proves that the deduplicated selector pairs cover exactly the cases produced by status dispatch. Schema witnesses are serialized, parsed back and validated again.

The parser, dialect conversion, contract extraction and reporting are outside these proofs. The checker models JSON values, so `1.0` and `1` are the same integer and `format` is an annotation. Wire-level lexical and format restrictions need separate checks. A finding identifies a field, body or parameter boundary. The checker does not generate a full HTTP exchange, validate every OpenAPI meta-schema rule, or model routing, transport, HTTP body restrictions or server behavior.

- Local `#/components/schemas/Name` references are resolved separately in each document. Simple local parameter, request-body and response references are also supported. Recursive or external references, unsupported annotation scope and expansion limits yield `unknown`. The checker performs no downloads.
- Unsupported features include security policies, callbacks, links, response headers, media ranges, binary content, direction-sensitive `readOnly` and `writeOnly` semantics, and nondefault parameter styles. JSON Schema inclusion retains the limits of `leanpact check`.
- Supported YAML includes block maps, indented sequences, quoted strings, plain names, JSON-like numbers and booleans, and single-line flow maps and lists such as `{type: object, required: [id], properties: {id: {type: integer}}}`. Quote numeric status codes and ambiguous scalars. Use a space after the colon of a plain map key. Anchors, aliases, merges, tags, multiline scalar syntax and duplicate keys are rejected. Convert other YAML to JSON with trusted tooling. Input size is bounded at 2 MiB per document.

## Machine output

Exit codes are 0 for compatible, 1 for incompatible, 2 for unknown and 3 for invalid input or arguments. The JSON report always contains `result`, `message`, `operationCounts` with old and new counts, and `findings`. When an error or an unsupported feature prevents the comparison, both counts are zero and `findings` is empty. Findings include `operation`, `location`, `direction`, `result`, `message` and an optional `counterexample`. Check for presence of the field because null is a valid witness. Structural changes such as removed operations can break compatibility without a JSON witness.

For a certified minimum the finding also contains `minimality` with `proven: true`, `metric: "witnessCost"` and the numeric `cost`. This certificate applies to the selected contract boundary after re-parsing the witness. For example, the finite source domain is the old schema for a request and the new schema for a response. Other valid counterexamples can omit `minimality` entirely.

Run `python3 -I scripts/check_openapi.py .lake/build/bin/leanpact` after building.
