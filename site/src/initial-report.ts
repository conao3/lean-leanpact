import type { Report } from "./report.ts"

/** The engine's answer for the first example, so the page opens with a result. */
export const initialReport: Report = {
  change: "narrowed",
  forward: {
    result: "incompatible",
    message: "the old schema accepts this instance but the new schema rejects it",
    counterexampleText: '{"nickname": null, "id": 0}',
    diagnostic: {
      schemaPointer: "/properties/nickname/type",
      instancePointer: "/nickname",
      reason:
        "optional property 'nickname' is constrained when present: value has the wrong JSON type",
      expectedText: '"string"',
      actualText: "null",
      precise: true,
    },
  },
  reverse: {
    result: "compatible",
    message: "every instance accepted by the old schema is accepted by the new schema",
  },
}
