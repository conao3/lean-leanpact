import { load } from "./load.ts"

self.addEventListener(
  "message",
  async ({ data }: MessageEvent<{ id: number; request: string }>) => {
    try {
      const report = (await load()).ccall("diff", "string", ["string"], [data.request])
      self.postMessage({ id: data.id, report })
    } catch {
      self.postMessage({ id: data.id })
    }
  },
)
