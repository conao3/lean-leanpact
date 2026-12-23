import type { Verdict } from "./report.ts"

const text = (schema: unknown) => JSON.stringify(schema, null, 2)
const object = (properties: Record<string, unknown>, rest: Record<string, unknown> = {}) =>
  text({ type: "object", properties, ...rest })

const id = { id: { type: "integer" } }

/** The tests run the engine on every pair and compare `result` and `value`. */
export const EXAMPLES = [
  {
    id: "optional",
    before: object(id, { required: ["id"] }),
    after: object({ ...id, nickname: { type: "string" } }, { required: ["id"] }),
    result: "incompatible",
    value: '{"nickname":null,"id":0}',
  },
  {
    id: "minimum",
    before: object({ age: { type: "integer", minimum: 17 } }, { required: ["age"] }),
    after: object({ age: { type: "integer", minimum: 18 } }, { required: ["age"] }),
    result: "incompatible",
    value: '{"age":17}',
  },
  {
    id: "required",
    before: object({ ...id, email: { type: "string" } }, { required: ["id"] }),
    after: object({ ...id, email: { type: "string" } }, { required: ["id", "email"] }),
    result: "incompatible",
    value: '{"id":0}',
  },
  {
    id: "closed",
    before: object(id, { required: ["id"] }),
    after: object(id, { required: ["id"], additionalProperties: false }),
    result: "incompatible",
    value: '{"id":0,"extra":null}',
  },
  {
    id: "enumRemoved",
    before: text({ enum: ["draft", "paid", "void"] }),
    after: text({ enum: ["draft", "paid"] }),
    result: "incompatible",
    value: '"void"',
  },
  {
    id: "enumAdded",
    before: text({ enum: ["draft", "paid"] }),
    after: text({ enum: ["draft", "paid", "void"] }),
    result: "compatible",
    value: undefined,
  },
  {
    id: "relaxed",
    before: object({ ...id, email: { type: "string" } }, { required: ["id", "email"] }),
    after: object({ ...id, email: { type: "string" } }, { required: ["id"] }),
    result: "compatible",
    value: undefined,
  },
  {
    id: "respelled",
    before: text({ type: "integer", exclusiveMinimum: 0 }),
    after: text({ type: "integer", minimum: 1 }),
    result: "compatible",
    value: undefined,
  },
] as const satisfies readonly {
  id: string
  before: string
  after: string
  result: Verdict
  value: string | undefined
}[]

export type Example = (typeof EXAMPLES)[number]
export type ExampleId = Example["id"]
