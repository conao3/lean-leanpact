import { StrictMode } from "react"
import { renderToString } from "react-dom/server"
import { App } from "./App.tsx"
import { LANGS } from "./copy.ts"
import { pageFile, renderHead, renderSitemap } from "./seo.ts"

export function renderFiles(template: string): { file: string; text: string }[] {
  const pages = LANGS.map((lang) => {
    const body = renderToString(
      <StrictMode>
        <App lang={lang} />
      </StrictMode>,
    )
    const text = template
      .replace('<html lang="en">', `<html lang="${lang}">`)
      .replace("<!--seo-head-->", () => renderHead(lang))
      .replace('<div id="root"></div>', () => `<div id="root">${body}</div>`)
    return { file: pageFile(lang), text }
  })
  return [...pages, { file: "sitemap.xml", text: renderSitemap() }]
}
