import { readdirSync, readFileSync } from "node:fs"
import { join } from "node:path"
import { describe, expect, it } from "vite-plus/test"
import { COPY, LANGS } from "./copy.ts"
import create from "./engine/engine.mjs"
import { EXAMPLES } from "./examples.ts"
import { initialReport } from "./initial-report.ts"
import { renderFiles } from "./prerender.tsx"
import type { Report } from "./report.ts"
import {
  ADSENSE_CLIENT,
  ADSENSE_SLOT,
  BASE,
  ORIGIN,
  pageFile,
  pagePath,
  pageUrl,
  parseLang,
} from "./seo.ts"

const root = join(import.meta.dirname, "..")
const read = (path: string) => readFileSync(join(root, path), "utf8")
const files = new Map(renderFiles(read("index.html")).map(({ file, text }) => [file, text]))
const page = (lang: (typeof LANGS)[number]) => files.get(pageFile(lang)) ?? ""
const all = (text: string, pattern: RegExp) => [...text.matchAll(pattern)].map((match) => match[1])

const engine = await create()
const compare = (before: string, after: string): Report =>
  JSON.parse(engine.ccall("diff", "string", ["string"], [JSON.stringify([before, after])]))

describe("examples", () => {
  for (const example of EXAMPLES) {
    it(`${example.id} matches the engine`, () => {
      const { forward } = compare(example.before, example.after)
      expect(forward.result).toBe(example.result)
      const value = forward.counterexampleText
      expect(value && JSON.stringify(JSON.parse(value))).toBe(example.value)
    })
  }

  it("prerenders the engine's report for the first example", () => {
    expect(compare(EXAMPLES[0].before, EXAMPLES[0].after)).toMatchObject(initialReport)
  })

  it("keeps integers that JavaScript would round", () => {
    const { forward } = compare('{"const":9007199254740993123456789}', "false")
    expect(forward.counterexampleText).toBe("9007199254740993123456789")
  })
})

describe("routes", () => {
  it("maps paths to languages", () => {
    expect(LANGS.map(pagePath)).toEqual([BASE, `${BASE}ja/`])
    expect(parseLang(`${BASE}ja`)).toBe("ja")
    expect(parseLang(`${BASE}ja/`)).toBe("ja")
    expect(parseLang(BASE)).toBe("en")
    expect(parseLang(`${BASE}japan/`)).toBe("en")
  })

  it("has a distinct title and description per language", () => {
    for (const key of ["title", "description", "heading"] as const) {
      expect(new Set(LANGS.map((lang) => COPY[lang][key])).size).toBe(LANGS.length)
    }
  })
})

describe.each(LANGS)("%s page", (lang) => {
  const html = page(lang)
  const head = html.slice(0, html.indexOf("</head>"))

  it("has one of each search tag", () => {
    expect(html).toContain(`<html lang="${lang}">`)
    expect(all(head, /<title>([^<]+)</g)).toEqual([COPY[lang].title])
    expect(all(head, /<meta name="description" content="([^"]+)"/g)).toEqual([
      COPY[lang].description,
    ])
    expect(all(head, /<link rel="canonical" href="([^"]+)"/g)).toEqual([pageUrl(lang)])
    expect(all(head, /<meta name="author" content="([^"]+)"/g)).toEqual(["conao3"])
    expect(all(head, /<meta property="og:image" content="([^"]+)"/g)).toEqual([
      `${ORIGIN}${BASE}og/${lang}.png`,
    ])
    expect(head).toContain('name="twitter:card" content="summary_large_image"')
    const properties = all(head, /<meta property="([^"]+)"/g)
    expect(new Set(properties).size).toBe(properties.length)
  })

  it("links every language and the default", () => {
    const links = all(head, /hreflang="([^"]+" href="[^"]+)"/g)
    expect(links).toEqual([
      `en" href="${pageUrl("en")}`,
      `ja" href="${pageUrl("ja")}`,
      `x-default" href="${pageUrl("en")}`,
    ])
  })

  it("has parseable structured data", () => {
    const [json] = all(head, /<script type="application\/ld\+json">(.*?)<\/script>/g)
    const data: { "@graph": { "@type": string }[] } = JSON.parse(json ?? "")
    expect(data["@graph"].map((node) => node["@type"])).toEqual([
      "WebPage",
      "WebApplication",
      "BreadcrumbList",
      "Person",
    ])
  })

  it("contains the text and the first result without JavaScript", () => {
    expect(all(html, /<h1[^>]*>([^<]+)</g)).toEqual([COPY[lang].heading])
    expect(html).toContain('data-verdict="incompatible"')
    expect(html).toContain(COPY[lang].limits[0])
    expect(html).toContain(COPY[lang].footer.articleHref)
    expect(all(html, /aria-current="page"[^>]*>([^<]+)</g)).toHaveLength(1)
  })

  it("links the Privacy Policy in the page language", () => {
    expect(COPY[lang].footer.privacy).toBe(
      lang === "en" ? "Privacy Policy" : "プライバシーポリシー",
    )
    expect(COPY[lang].footer.privacyHref).toBe(`https://s.conao3.com/${lang}/privacy/`)
    expect(html).toContain(`href="${COPY[lang].footer.privacyHref}"`)
    expect(html).toContain(`>${COPY[lang].footer.privacy}</a>`)
  })

  it("loads AdSense on public pages and labels the ad slot", () => {
    expect(ADSENSE_CLIENT).toBe("ca-pub-6967466971667895")
    expect(ADSENSE_SLOT).toBe("9006764347")
    expect(COPY[lang].adLabel).toBe(lang === "en" ? "Advertisements" : "広告")
    expect(all(head, /<meta name="google-adsense-account" content="([^"]+)"/g)).toEqual([
      ADSENSE_CLIENT,
    ])
    expect(
      all(
        head,
        /<script async src="https:\/\/pagead2\.googlesyndication\.com\/pagead\/js\/adsbygoogle\.js\?client=([^"]+)" crossorigin="anonymous"><\/script>/g,
      ),
    ).toEqual([ADSENSE_CLIENT])
    expect(all(html, /data-ad-client="([^"]+)"/g)).toEqual([ADSENSE_CLIENT])
    expect(all(html, /data-ad-slot="([^"]+)"/g)).toEqual(["9006764347"])
    expect(all(html, /data-ad-format="([^"]+)"/g)).toEqual(["auto"])
    expect(all(html, /data-full-width-responsive="([^"]+)"/g)).toEqual(["true"])
    expect(all(html, /<aside[^>]*aria-label="([^"]+)"/g)).toEqual([COPY[lang].adLabel])
    expect(html).toContain(`>${COPY[lang].adLabel}</p>`)
  })

  it("reserves space for the ad slot", () => {
    expect(html).toContain(
      'class="adsbygoogle block min-h-[250px] overflow-hidden md:min-h-[280px]"',
    )
    expect(html).toContain("min-h-[250px]")
    expect(html).toContain("md:min-h-[280px]")
    expect(html).toContain("overflow-hidden")
  })
})

describe("published text", () => {
  const published = {
    ...Object.fromEntries(files),
    "404.html": read("public/404.html"),
    "llms.txt": read("public/llms.txt"),
    _headers: read("public/_headers"),
  }

  it("does not use banned punctuation", () => {
    for (const [name, text] of Object.entries(published)) {
      expect(text.match(/[\u00b7\u30fb\u2014]/g), name).toBeNull()
    }
  })

  it("keeps the 404 page out of search and links back", () => {
    expect(published["404.html"]).toContain('<meta name="robots" content="noindex" />')
    expect(published["404.html"]).toContain(`href="${BASE}"`)
  })

  it("keeps AdSense off the 404 page", () => {
    expect(
      published["404.html"].match(
        /google-adsense-account|adsbygoogle|googlesyndication|ca-pub-/gi,
      ) ?? [],
    ).toEqual([])
  })

  it("scopes every header rule to the base path", () => {
    const rules = published["_headers"].split("\n").filter((line) => /^\S/.test(line))
    expect(rules.length).toBeGreaterThan(0)
    for (const rule of rules) expect(rule.startsWith(BASE), rule).toBe(true)
    expect(published["_headers"]).not.toMatch(/s\.conao3\.com\/(?!tools\/json-schema-diff\/)/)
  })

  it("lists every page in the sitemap", () => {
    expect(all(files.get("sitemap.xml") ?? "", /<loc>([^<]+)</g)).toEqual(LANGS.map(pageUrl))
  })

  it("has the image and icon files", () => {
    const names = readdirSync(join(root, "public"), { recursive: true })
    for (const name of [
      "favicon.svg",
      "favicon.ico",
      "apple-touch-icon.png",
      "og/en.png",
      "og/ja.png",
    ]) {
      expect(names).toContain(name)
    }
  })
})
