/** The JSON written by engine/Bridge.lean. `…Text` fields keep exact numbers. */
export type Verdict = "compatible" | "incompatible" | "unknown" | "error"
export type Change =
  | "equivalent"
  | "widened"
  | "narrowed"
  | "incomparable"
  | "different"
  | "unknown"
  | "error"
export type Diagnostic = {
  schemaPointer: string | null
  instancePointer: string | null
  reason: string
  expectedText: string
  actualText: string
  precise: boolean
}
export type Outcome = {
  result: Verdict
  message: string
  reasonCode?:
    | "unsupported-keyword"
    | "reference"
    | "resource-limit"
    | "witness-serialization"
    | "inconclusive"
  counterexampleText?: string
  diagnostic?: Diagnostic
  unsupported?: { old: string[]; new: string[] }
}
export type Report = { change: Change; forward: Outcome; reverse: Outcome }
