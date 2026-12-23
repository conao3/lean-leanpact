// The host root belongs to another Worker. A built file that points outside
// the base path would load that site's files, so reject it here.
import assert from "node:assert/strict"
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { join } from "node:path"

const base = "/tools/json-schema-diff/"
const dist = new URL("../dist/", import.meta.url).pathname
let checked = 0
for (const name of readdirSync(dist, { recursive: true })) {
  if (!/\.(html|css|js)$/.test(name)) continue
  const text = readFileSync(join(dist, name), "utf8")
  const pattern = name.endsWith(".html")
    ? /\s(?:href|src)="(\/[^"]*)"/g
    : /(?:url\(|["'`])(\/(?:tools|assets|og|src)\/[^"'`)]*)/g
  for (const [, url] of text.matchAll(pattern)) {
    assert.ok(url.startsWith(base), `${name} refers to ${url}`)
    const path = url.slice(base.length)
    const file = path === "" || path.endsWith("/") ? `${path}index.html` : path
    // JavaScript also holds page prefixes; only names with an extension are files.
    if (/\.\w+$/.test(file))
      assert.ok(existsSync(join(dist, file)), `${name} refers to missing ${url}`)
    checked++
  }
}
assert.ok(checked > 10)
console.log(`${checked} local references stay under ${base}`)
