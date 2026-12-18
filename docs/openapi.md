# OpenAPI compatibility

`schemafits openapi [--json] OLD NEW` compares the declared JSON boundary of two OpenAPI 3.1.x documents offline. Start with:

    schemafits openapi examples/openapi/pets-old.yaml examples/openapi/pets-new.json

The new query parameter minimum excludes the old value zero. Text lists the operation and boundary that changed; JSON includes the engine-verified counterexample when a schema difference is witnessed.

## Directions and guarantees

For an operation present in both documents, checking a request parameter or body requires **old ⊆ new**. A response contract requires **new ⊆ old**: clients built against the old response contract must accept everything the new server declares. The executable uses `SchemaFits.apiDirectedCheck`; the Lean kernel checks `apiRequestCompatible` and `apiResponseCompatible` for its parsed schema inputs. This is not a formal verification of the OpenAPI projection, input parser, HTTP serialization, route matching or server behavior. Schema witnesses are revalidated after JSON serialization. A finding about a field, body or parameter is a difference at that contract boundary, not a generated full HTTP exchange.

Paths and methods identify operations. A removed operation breaks the documented surface; new operations are allowed. Path-level parameters are inherited unless overridden by an operation parameter with the same location and name. Header parameter names are compared case-insensitively. Adding a required parameter or making a parameter/body required is reported; changing undocumented optional parameter handling or serialization is unknown. Request media types cannot be removed. A newly documented response code or response medium not accepted by the old explicit contract breaks that boundary; removing a possible response is safe. Content entries without a schema accept any JSON value. Metadata such as descriptions does not participate in compatibility.

## Input boundaries

- No downloads, OpenAPI servers, external resolvers or subprocesses are used. Local `#/components/schemas/Name` references are resolved independently in each document. Validation siblings of a schema reference apply in addition to its referenced schema. Simple local parameter, request-body and response references are supported. Recursive/external refs, unsupported annotation scope, and expansion limits yield unknown. This is a compatibility checker, not a full OpenAPI meta-schema validator.
- OpenAPI 3.0 is explicitly unknown, not interpreted as Draft 2020-12. Unsupported settings such as security policies, callbacks, links, response headers, media ranges, wildcard/default response selectors, binary content, readOnly/writeOnly semantics, and nondefault parameter serialization are conservatively reported rather than discarded. Only exact lowercase application/json and application/*+json names (not wildcard strings) are handled.
- For YAML, use block maps, indent-based sequences (including `- name: value`), single/double quoted scalars, plain names, JSON-like booleans/numbers and JSON flow collections. Plain string name lists such as `required: [id, name]` are supported. Quote status codes, numeric version strings and ambiguous scalars. Anchors, aliases, merges, tags, multiline scalars and general YAML flow syntax are not approximated. Convert unsupported YAML to JSON in the caller's trusted tooling first. Inputs are limited to 2 MiB per document and bounded schema expansion.
- General schema logic and counterexample search retain `schemafits check` limitations: failing to prove inclusion is not evidence of incompatibility.

## Output

Exit codes: 0 compatible, 1 incompatible, 2 unknown (including unsupported), 3 invalid input/arguments. JSON fields: `result`, `message`, `operationCounts: {old,new}`, and `findings`. Each finding has `operation`, `location`, `direction` (request/response), `result`, `message`, and optional `counterexample`. Input errors before projection have no completed operation count. Existing `check` and `validate` CLI flags and behavior are unchanged.

Run `python3 -I scripts/check_openapi.py .lake/build/bin/schemafits` after building.
