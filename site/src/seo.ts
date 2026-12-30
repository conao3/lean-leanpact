import { COPY, LANGS, type Lang } from "./copy.ts"

export const ORIGIN = "https://s.conao3.com"
export const BASE = "/tools/json-schema-diff/"
export const REPOSITORY = "https://github.com/conao3/lean-leanpact"
export const ADSENSE_CLIENT: string = "ca-pub-6967466971667895"
export const ADSENSE_SLOT = "9006764347"

if (ADSENSE_CLIENT !== "" && !/^ca-pub-\d{16}$/.test(ADSENSE_CLIENT))
  throw new Error("ADSENSE_CLIENT must be empty or match ca-pub followed by 16 digits")

export const pagePath = (lang: Lang) => (lang === "en" ? BASE : `${BASE}${lang}/`)
export const pageUrl = (lang: Lang) => ORIGIN + pagePath(lang)
export const pageFile = (lang: Lang) => `${pagePath(lang).slice(BASE.length)}index.html`

export function parseLang(pathname: string): Lang {
  return `${pathname.replace(/\/+$/, "")}/` === pagePath("ja") ? "ja" : "en"
}

const alternates = [
  ...LANGS.map((lang) => ({ hreflang: lang as string, href: pageUrl(lang) })),
  { hreflang: "x-default", href: pageUrl("en") },
]

const author = {
  "@type": "Person",
  "@id": `${ORIGIN}${BASE}#author`,
  name: "conao3",
  url: "https://s.conao3.com/en/portfolio/",
  image: "https://s.conao3.com/assets/icon.jpg",
  jobTitle: "Software Engineer",
  sameAs: [
    "https://github.com/conao3",
    "https://x.com/conao_3",
    "https://www.linkedin.com/in/conao3/",
    "https://techbookfest.org/organization/b48gui73eygdZDs02kqB1C",
  ],
}

/** The host's WebSite is the blog, so this page describes itself as a WebPage of it. */
export function structuredData(lang: Lang) {
  const t = COPY[lang]
  const url = pageUrl(lang)
  return {
    "@context": "https://schema.org",
    "@graph": [
      {
        "@type": "WebPage",
        "@id": `${url}#webpage`,
        url,
        name: t.title,
        description: t.description,
        inLanguage: lang,
        isPartOf: { "@type": "WebSite", name: "Conao3 Notes", url: `${ORIGIN}/` },
        breadcrumb: { "@id": `${url}#breadcrumb` },
        mainEntity: { "@id": `${url}#app` },
        primaryImageOfPage: `${ORIGIN}${BASE}og/${lang}.png`,
      },
      {
        "@type": "WebApplication",
        "@id": `${url}#app`,
        url,
        name: t.heading,
        description: t.description,
        inLanguage: lang,
        applicationCategory: "DeveloperApplication",
        operatingSystem: "Any",
        isAccessibleForFree: true,
        offers: { "@type": "Offer", price: 0, priceCurrency: "USD" },
        image: `${ORIGIN}${BASE}og/${lang}.png`,
        author: { "@id": author["@id"] },
      },
      {
        "@type": "BreadcrumbList",
        "@id": `${url}#breadcrumb`,
        itemListElement: [
          { "@type": "ListItem", position: 1, name: "Conao3 Notes", item: `${ORIGIN}/` },
          { "@type": "ListItem", position: 2, name: t.footer.tools, item: `${ORIGIN}/sites/` },
          { "@type": "ListItem", position: 3, name: t.heading, item: url },
        ],
      },
      author,
    ],
  }
}

const escape = (value: string) =>
  value.replaceAll("&", "&amp;").replaceAll('"', "&quot;").replaceAll("<", "&lt;")

function tag(name: string, attributes: Record<string, string>) {
  const list = Object.entries(attributes).map(([key, value]) => `${key}="${escape(value)}"`)
  return `<${name} ${list.join(" ")} />`
}

const ogLocale: Record<Lang, string> = { en: "en_US", ja: "ja_JP" }

export function renderHead(lang: Lang): string {
  const t = COPY[lang]
  const named = (name: string, content: string) => tag("meta", { name, content })
  const property = (key: string, content: string) => tag("meta", { property: key, content })
  const adsense =
    ADSENSE_CLIENT === ""
      ? []
      : [
          named("google-adsense-account", ADSENSE_CLIENT),
          `<script async src="https://pagead2.googlesyndication.com/pagead/js/adsbygoogle.js?client=${escape(ADSENSE_CLIENT)}" crossorigin="anonymous"></script>`,
        ]
  return [
    `<title>${escape(t.title)}</title>`,
    named("description", t.description),
    named("author", "conao3"),
    ...adsense,
    tag("link", { rel: "canonical", href: pageUrl(lang) }),
    ...alternates.map((link) => tag("link", { rel: "alternate", ...link })),
    property("og:title", t.title),
    property("og:description", t.description),
    property("og:type", "website"),
    property("og:url", pageUrl(lang)),
    property("og:image", `${ORIGIN}${BASE}og/${lang}.png`),
    property("og:image:width", "1200"),
    property("og:image:height", "630"),
    property("og:image:alt", t.heading),
    property("og:site_name", "Conao3 Notes"),
    property("og:locale", ogLocale[lang]),
    ...LANGS.filter((other) => other !== lang).map((other) =>
      property("og:locale:alternate", ogLocale[other]),
    ),
    named("twitter:card", "summary_large_image"),
    named("twitter:site", "@conao_3"),
    named("twitter:creator", "@conao_3"),
    `<script type="application/ld+json">${JSON.stringify(structuredData(lang)).replaceAll("<", "\\u003c")}</script>`,
  ].join("\n    ")
}

export function renderSitemap(): string {
  const links = alternates
    .map((link) => `    ${tag("xhtml:link", { rel: "alternate", ...link })}`)
    .join("\n")
  const pages = LANGS.map((lang) => `  <url>\n    <loc>${pageUrl(lang)}</loc>\n${links}\n  </url>`)
  return `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" xmlns:xhtml="http://www.w3.org/1999/xhtml">
${pages.join("\n")}
</urlset>
`
}
