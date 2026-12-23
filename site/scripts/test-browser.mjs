// Drive the built site in Chromium at the production path, with a decoy at the
// host root. Usage: node scripts/test-browser.mjs [SCREENSHOT_DIRECTORY]
// Set SITE_ORIGIN to test a running server (such as wrangler dev) instead.
import assert from "node:assert/strict"
import { spawn } from "node:child_process"
import { once } from "node:events"
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises"
import { createServer } from "node:http"
import { tmpdir } from "node:os"
import { extname, join } from "node:path"
import { setTimeout as pause } from "node:timers/promises"

const base = "/tools/json-schema-diff/"
const dist = new URL("../dist/", import.meta.url).pathname
const shots = process.argv[2]
const types = {
  ".html": "text/html; charset=utf-8",
  ".js": "text/javascript",
  ".css": "text/css",
  ".svg": "image/svg+xml",
  ".wasm": "application/wasm",
  ".jpg": "image/jpeg",
}
const strays = []
const server = createServer(async (request, response) => {
  const { pathname } = new URL(request.url, "http://localhost")
  try {
    if (!pathname.startsWith(base)) {
      strays.push(pathname)
      throw Error("outside the base path")
    }
    const path = pathname.slice(base.length)
    const file = path === "" || path.endsWith("/") ? `${path}index.html` : path
    const body = await readFile(join(dist, file))
    response
      .writeHead(200, { "Content-Type": types[extname(file)] ?? "application/octet-stream" })
      .end(body)
  } catch {
    response.writeHead(404).end()
  }
})
let origin = process.env.SITE_ORIGIN
if (!origin) {
  await once(server.listen(0, "127.0.0.1"), "listening")
  origin = `http://127.0.0.1:${server.address().port}`
}

const profile = await mkdtemp(join(tmpdir(), "site-"))
const chrome = spawn(
  process.env.CHROMIUM ?? "chromium",
  [
    "--headless",
    "--disable-gpu",
    "--no-first-run",
    "--disable-background-networking",
    "--disable-dev-shm-usage",
  ].concat("--remote-debugging-pipe", `--user-data-dir=${profile}`, "about:blank"),
  { stdio: ["ignore", "ignore", "ignore", "pipe", "pipe"] },
)
const pending = new Map()
const problems = []
let sequence = 0
let sessionId
let wire = ""
chrome.stdio[4].setEncoding("utf8").on("data", (chunk) => {
  wire += chunk
  for (let end; (end = wire.indexOf("\0")) >= 0; wire = wire.slice(end + 1)) {
    const message = JSON.parse(wire.slice(0, end))
    if (message.id) {
      const { resolve, reject } = pending.get(message.id)
      pending.delete(message.id)
      if (message.error) reject(Error(JSON.stringify(message.error)))
      else resolve(message.result)
    } else if (message.method === "Runtime.exceptionThrown") {
      problems.push(
        message.params.exceptionDetails.exception?.description ??
          message.params.exceptionDetails.text,
      )
    } else if (
      message.method === "Runtime.consoleAPICalled" &&
      ["error", "warning"].includes(message.params.type)
    ) {
      problems.push(message.params.args.map((arg) => arg.value ?? arg.description).join(" "))
    } else if (message.method === "Log.entryAdded" && message.params.entry.level === "error") {
      problems.push(`${message.params.entry.text} ${message.params.entry.url}`)
    }
  }
})
function call(method, params = {}) {
  const id = ++sequence
  chrome.stdio[3].write(`${JSON.stringify({ id, method, params, sessionId })}\0`)
  return new Promise((resolve, reject) => {
    pending.set(id, { resolve, reject })
    setTimeout(() => reject(Error(`${method} timed out`)), 60_000).unref()
  })
}
async function evaluate(expression) {
  const { result, exceptionDetails } = await call("Runtime.evaluate", {
    expression,
    returnByValue: true,
    awaitPromise: true,
  })
  if (exceptionDetails)
    throw Error(exceptionDetails.exception?.description ?? exceptionDetails.text)
  return result.value
}
async function until(expression) {
  const deadline = Date.now() + 15_000
  while (!(await evaluate(expression))) {
    if (Date.now() > deadline)
      throw Error(
        `Timed out: ${expression}\n${await evaluate("document.querySelector('main').innerText.slice(0, 1500)")}`,
      )
    await pause(50)
  }
}
const verdict = (name) =>
  until(`document.querySelector('[data-verdict]')?.dataset.verdict === ${JSON.stringify(name)}`)
const value = () => evaluate("document.querySelector('[data-verdict] [data-value]')?.textContent")
const click = (selector) => evaluate(`document.querySelector(${JSON.stringify(selector)}).click()`)
async function type(before, after) {
  await evaluate(`(() => {
    const set = Object.getOwnPropertyDescriptor(HTMLTextAreaElement.prototype, "value").set
    const areas = document.querySelectorAll("textarea")
    const texts = ${JSON.stringify([before, after])}
    texts.forEach((text, i) => {
      set.call(areas[i], text)
      areas[i].dispatchEvent(new Event("input", { bubbles: true }))
    })
  })()`)
  await until("document.querySelector('[data-verdict]').dataset.verdict === 'running'")
}
const size = (width, height, mobile = false) =>
  call("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor: 1, mobile })
async function shot(name, full = false) {
  if (!shots) return
  const { data } = await call("Page.captureScreenshot", {
    format: "png",
    captureBeyondViewport: full,
  })
  await writeFile(join(shots, `${name}.png`), Buffer.from(data, "base64"))
}
const overflow = `(() => [...document.querySelectorAll("body *")].filter((el) => {
  const box = el.getBoundingClientRect()
  return box.width > 0 && box.right > innerWidth + 1 && !el.closest("[data-scroll-x], pre, dd")
}).length + Number(document.documentElement.scrollWidth > innerWidth))()`

try {
  const { targetId } = await call("Target.createTarget", { url: "about:blank" })
  const attached = await call("Target.attachToTarget", { targetId, flatten: true })
  sessionId = attached.sessionId
  await Promise.all(["Runtime.enable", "Log.enable", "Page.enable"].map((method) => call(method)))
  await size(1280, 900)

  for (const [path, lang] of [
    ["", "en"],
    ["ja/", "ja"],
  ]) {
    await call("Page.navigate", { url: `${origin}${base}${path}` })
    await until(`document.readyState === "complete" && document.documentElement.lang === "${lang}"`)
    // React has attached its event handlers once the buttons hold its props.
    await until(
      "Object.keys(document.querySelector('[data-example]') ?? {}).some((key) => key.startsWith('__reactProps'))",
    )
    await verdict("incompatible")
    assert.deepEqual(JSON.parse(await value()), { id: 0, nickname: null })
    await shot(`${lang}-1280`)

    await click("[data-example=minimum]")
    await until("document.querySelector('[data-verdict] [data-value]')?.textContent.includes('17')")
    assert.match(
      await evaluate("document.querySelector('[data-verdict]').innerText"),
      /properties\/age\/minimum/,
    )
    await click("[data-swap]")
    await verdict("compatible")
    assert.equal(
      await evaluate("document.querySelector('[data-reverse]').dataset.reverse"),
      "incompatible",
    )
    await shot(`${lang}-compatible`)
    await type('{"type":"integer","exclusiveMinimum":0}', '{"type":"integer","minimum":1}')
    await verdict("compatible")
    assert.equal(
      await evaluate("document.querySelector('[data-change]').dataset.change"),
      "equivalent",
    )
    await type('{"const":9007199254740993123456789}', "false")
    await verdict("incompatible")
    assert.equal(await value(), "9007199254740993123456789")
    await type('{"type":"string"}', '{"type":"string","pattern":"(?=abc)"}')
    await verdict("unknown")
    assert.match(await evaluate("document.querySelector('[data-verdict]').innerText"), /pattern/)
    await shot(`${lang}-unknown`)
    await type("{", "{}")
    await verdict("error")
    await shot(`${lang}-error`)
    await type(" ".repeat(70_000), "{}").catch(() => {})
    await verdict("none")
    await click("[data-example=optional]")
    await verdict("incompatible")

    for (const [width, height] of [
      [1280, 900],
      [768, 1024],
      [390, 844],
      [320, 700],
    ]) {
      await size(width, height, width < 700)
      assert.equal(await evaluate(overflow), 0, `${lang} overflows at ${width}px`)
      assert.equal(
        await evaluate(
          "[...document.querySelectorAll('body *')].filter((el) => el.innerText && parseFloat(getComputedStyle(el).fontSize) < 12).length",
        ),
        0,
      )
      if (width === 390 || width === 1280) await shot(`${lang}-${width}-full`, true)
    }
    await size(1280, 900)
    if (lang === "en" && shots) {
      await call("Emulation.setEmulatedMedia", {
        features: [{ name: "prefers-color-scheme", value: "dark" }],
      })
      await shot("en-dark", true)
      await call("Emulation.setEmulatedMedia", { features: [] })
    }
  }
  assert.deepEqual(problems, [])

  // When the worker script does not load, the page runs the engine itself.
  await call("Page.addScriptToEvaluateOnNewDocument", {
    source: `window.Worker = class extends EventTarget {
      constructor() { super(); window.brokenWorkers = (window.brokenWorkers ?? 0) + 1 }
      postMessage() { setTimeout(() => this.dispatchEvent(new Event("error"))) }
      terminate() {}
    }`,
  })
  await call("Page.navigate", { url: `${origin}${base}?worker=broken` })
  await until(
    "location.search === '?worker=broken' && Object.keys(document.querySelector('[data-example]') ?? {}).some((key) => key.startsWith('__reactProps'))",
  )
  await click("[data-example=minimum]")
  await until("document.querySelector('[data-verdict] [data-value]')?.textContent.includes('17')")
  await click("[data-swap]")
  await verdict("compatible")
  assert.equal(await evaluate("window.brokenWorkers"), 1)
  assert.deepEqual(problems, [])

  assert.deepEqual(
    strays.filter((path) => path !== "/favicon.ico"),
    [],
  )
  console.log(
    "Chromium: verdicts, exact numbers, limits, layouts and both languages passed with no console errors",
  )
} finally {
  chrome.kill()
  await once(chrome, "exit")
  server.close()
  await rm(profile, { recursive: true, force: true, maxRetries: 8, retryDelay: 100 })
}
