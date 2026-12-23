import type { Report } from "./report.ts"

const TIMEOUT_MS = 15_000
export const INPUT_LIMIT = 65_536

type Pending = {
  id: number
  request: string
  settle: (report: Report | undefined) => void
  timer: number
}

let worker: Worker | undefined
let workerUnavailable = false
let pending: Pending | undefined
let nextId = 0

function finish(report: Report | undefined) {
  if (!pending) return
  clearTimeout(pending.timer)
  const { settle } = pending
  pending = undefined
  settle(report)
}

/** A timeout or a crash leaves the engine unusable, so the next call starts a new worker. */
function fail() {
  worker?.terminate()
  worker = undefined
  finish(undefined)
}

async function compareHere({ id, request }: Pending) {
  let report: Report | undefined
  try {
    const { load } = await import("./load.ts")
    const engine = await load()
    report = JSON.parse(engine.ccall("diff", "string", ["string"], [request]))
  } catch {
    report = undefined
  }
  if (pending?.id === id) finish(report)
}

/** The worker script did not load, so run the engine on the page instead. */
function leaveWorker() {
  workerUnavailable = true
  worker?.terminate()
  worker = undefined
  if (pending) void compareHere(pending)
}

function start(): Worker {
  const created = new Worker(new URL("./worker.ts", import.meta.url), { type: "module" })
  created.addEventListener("error", leaveWorker)
  created.addEventListener("message", ({ data }: MessageEvent<{ id: number; report?: string }>) => {
    if (data.id !== pending?.id) return
    if (data.report === undefined) fail()
    else finish(JSON.parse(data.report))
  })
  return created
}

/** Compare two schema texts. Resolves to undefined when the engine could not answer. */
export function compare(before: string, after: string): Promise<Report | undefined> {
  // The engine cannot be interrupted: replace it instead of queueing behind stale input.
  if (pending) fail()
  return new Promise((settle) => {
    const request = JSON.stringify([before, after])
    pending = { id: ++nextId, request, settle, timer: window.setTimeout(fail, TIMEOUT_MS) }
    if (workerUnavailable) {
      void compareHere(pending)
      return
    }
    try {
      worker ??= start()
      worker.postMessage({ id: pending.id, request })
    } catch {
      leaveWorker()
    }
  })
}
