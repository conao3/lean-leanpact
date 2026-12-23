import create from "./engine/engine.mjs"
import wasmUrl from "./engine/engine.wasm?url"

let engine: ReturnType<typeof create> | undefined

export function load() {
  engine ??= create({ locateFile: () => new URL(wasmUrl, import.meta.url).href })
  return engine
}
