import tailwindcss from "@tailwindcss/vite"
import react from "@vitejs/plugin-react"
import { mkdir, readFile, writeFile } from "node:fs/promises"
import { dirname, join, resolve } from "node:path"
import { defineConfig, runnerImport, type Plugin } from "vite-plus"
import { BASE } from "./src/seo.ts"

/** Write every page as complete HTML, so the text does not depend on JavaScript. */
function prerender(): Plugin {
  let root = ""
  let outDir = ""
  const assets = new Map<string, string>()
  return {
    name: "prerender",
    apply: "build",
    configResolved(config) {
      root = config.root
      outDir = resolve(root, config.build.outDir)
    },
    writeBundle(_options, bundle) {
      for (const item of Object.values(bundle)) {
        if (item.type !== "asset") continue
        for (const source of item.originalFileNames) assets.set(`/${source}`, BASE + item.fileName)
      }
    },
    closeBundle: {
      order: "post",
      sequential: true,
      async handler() {
        const { module } = await runnerImport<typeof import("./src/prerender.tsx")>(
          "/src/prerender.tsx",
          { root, configFile: false, mode: "production", logLevel: "error", plugins: [react()] },
        )
        const template = await readFile(join(outDir, "index.html"), "utf8")
        for (const { file, text } of module.renderFiles(template)) {
          let output = text
          for (const [source, url] of assets) output = output.replaceAll(source, url)
          await mkdir(dirname(join(outDir, file)), { recursive: true })
          await writeFile(join(outDir, file), output)
        }
      },
    },
  }
}

export default defineConfig({
  base: BASE,
  plugins: [react(), tailwindcss(), prerender()],
  worker: { format: "es" },
  build: { target: "es2023", assetsInlineLimit: 0 },
  fmt: {
    semi: false,
    singleQuote: false,
    trailingComma: "all",
    sortPackageJson: false,
    ignorePatterns: ["dist/**", "src/engine/**", "engine/**"],
  },
  lint: {
    ignorePatterns: ["dist/**", "src/engine/**", "engine/**"],
    categories: { correctness: "error", suspicious: "warn" },
    // The rule is for windows. A worker's postMessage has no target origin.
    rules: { "unicorn/require-post-message-target-origin": "off" },
    options: { typeAware: true, typeCheck: true },
  },
  test: { include: ["src/**/*.test.ts"] },
})
