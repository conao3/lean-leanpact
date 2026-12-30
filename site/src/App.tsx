import { ArrowLeftRight } from "lucide-react"
import { useEffect, useRef, useState } from "react"
import { Button, Label, Link, TextArea, TextField } from "react-aria-components"
import { AdSlot } from "./AdSlot.tsx"
import { COPY, LANGS, type Lang } from "./copy.ts"
import { compare, INPUT_LIMIT } from "./engine.ts"
import { EXAMPLES, type Example } from "./examples.ts"
import { Footer, GithubIcon } from "./Footer.tsx"
import { initialReport } from "./initial-report.ts"
import { button, Result, type Status } from "./Result.tsx"
import { BASE, pagePath, REPOSITORY } from "./seo.ts"

const FIRST = EXAMPLES[0]
const FEATURED = EXAMPLES.slice(0, 4)
const DEBOUNCE_MS = 300
const COMMAND = "npx @conao3/leanpact check old.json new.json"

function Editor({
  label,
  value,
  onChange,
}: {
  label: string
  value: string
  onChange: (text: string) => void
}) {
  return (
    <TextField value={value} onChange={onChange} className="flex min-w-0 flex-col">
      <Label className="mb-1.5 font-semibold">{label}</Label>
      <TextArea
        spellCheck={false}
        autoCapitalize="off"
        autoCorrect="off"
        className="h-64 resize-y rounded-lg border border-line bg-card p-4 font-mono text-base leading-6 md:h-72 md:text-[0.9375rem]"
      />
    </TextField>
  )
}

export function App({ lang }: { lang: Lang }) {
  const t = COPY[lang]
  const [before, setBefore] = useState<string>(FIRST.before)
  const [after, setAfter] = useState<string>(FIRST.after)
  const [report, setReport] = useState(initialReport)
  const [status, setStatus] = useState<Status>("done")
  const [attempt, setAttempt] = useState(0)
  const tool = useRef<HTMLElement>(null)
  // The build already contains the answer for the first example.
  const answered = useRef(`${FIRST.before}\n${FIRST.after}\n0`)

  useEffect(() => {
    const key = `${before}\n${after}\n${attempt}`
    if (answered.current === key) return undefined
    answered.current = key
    if (Math.max(before.length, after.length) > INPUT_LIMIT) {
      setStatus("tooLong")
      return undefined
    }
    setStatus("running")
    let current = true
    const timer = window.setTimeout(async () => {
      const next = await compare(before, after)
      if (!current) return
      if (next) setReport(next)
      setStatus(next ? "done" : "failed")
    }, DEBOUNCE_MS)
    return () => {
      current = false
      answered.current = ""
      window.clearTimeout(timer)
    }
  }, [before, after, attempt])

  const show = (example: Example) => {
    setBefore(example.before)
    setAfter(example.after)
  }

  return (
    <>
      <header className="border-b border-line bg-card">
        <div className="mx-auto flex h-14 max-w-6xl items-center gap-2 px-4 md:gap-3 md:px-8">
          <Link
            href={pagePath(lang)}
            className="flex items-center gap-2 text-sm font-semibold whitespace-nowrap md:text-base"
          >
            <img src={`${BASE}favicon.svg`} alt="" width={28} height={28} />
            JSON Schema Diff
          </Link>
          <Link
            href={t.footer.portfolioHref}
            className="hidden text-sm text-mute hover:text-ink hover:underline md:inline"
          >
            by conao3
          </Link>
          <nav aria-label={t.langNav} className="ml-auto flex text-sm">
            {LANGS.map((other) => (
              <a
                key={other}
                href={pagePath(other)}
                hrefLang={other}
                lang={other}
                aria-current={other === lang ? "page" : undefined}
                className="rounded-md px-1.5 py-1.5 whitespace-nowrap text-mute md:px-2.5 hover:text-ink aria-[current=page]:bg-sunken aria-[current=page]:font-semibold aria-[current=page]:text-ink"
              >
                {{ en: "English", ja: "日本語" }[other]}
              </a>
            ))}
          </nav>
          <Link
            href={REPOSITORY}
            aria-label={t.source}
            className="hidden p-1.5 hover:text-forest md:block"
          >
            <GithubIcon size={20} />
          </Link>
        </div>
      </header>
      <main className="mx-auto max-w-6xl px-4 md:px-8">
        <div className="max-w-3xl pt-8 pb-6">
          <h1 className="text-3xl leading-tight font-bold tracking-tight text-balance md:text-4xl">
            {t.heading}
          </h1>
          <p className="mt-3 text-lg text-mute">{t.lead}</p>
        </div>
        <section ref={tool} aria-label={t.tool} className="scroll-mt-4">
          <div className="mb-4 flex flex-wrap items-center gap-2">
            <span className="text-sm text-mute">{t.tryLabel}</span>
            {FEATURED.map((example) => (
              <Button
                key={example.id}
                data-example={example.id}
                aria-pressed={before === example.before && after === example.after}
                className={`${button} aria-pressed:border-forest aria-pressed:bg-forest aria-pressed:text-on-forest`}
                onPress={() => show(example)}
              >
                {t.examples[example.id]}
              </Button>
            ))}
            <Button
              data-swap
              className={`${button} md:ml-auto`}
              onPress={() => {
                setBefore(after)
                setAfter(before)
              }}
            >
              <ArrowLeftRight size={16} aria-hidden />
              {t.swap}
            </Button>
          </div>
          <div className="grid gap-4 md:grid-cols-2">
            <Editor label={t.before} value={before} onChange={setBefore} />
            <Editor label={t.after} value={after} onChange={setAfter} />
          </div>
          <p className="mt-2 mb-4 text-sm text-mute">{t.privacy}</p>
          <Result report={report} status={status} onRetry={() => setAttempt(attempt + 1)} t={t} />
        </section>
        <section className="mt-14">
          <h2 className="text-2xl font-bold">{t.tableHeading}</h2>
          <p className="mt-2 max-w-3xl">{t.tableLead}</p>
          <div data-scroll-x className="mt-4 overflow-x-auto rounded-lg border border-line bg-card">
            <table className="w-full min-w-[42rem] text-left text-[0.9375rem]">
              <thead className="border-b border-line text-sm text-mute">
                <tr>
                  <th className="px-4 py-2.5 font-semibold">{t.columns.change}</th>
                  <th className="px-4 py-2.5 font-semibold">{t.columns.result}</th>
                  <th className="px-4 py-2.5 font-semibold">{t.columns.value}</th>
                  <td />
                </tr>
              </thead>
              <tbody>
                {EXAMPLES.map((example) => (
                  <tr key={example.id} className="border-b border-line last:border-0">
                    <th className="px-4 py-2 font-normal">{t.examples[example.id]}</th>
                    <td
                      className={`px-4 py-2 font-semibold whitespace-nowrap ${example.result === "compatible" ? "text-good" : "text-bad"}`}
                    >
                      {t.verdict[example.result]}
                    </td>
                    <td className="px-4 py-2 font-mono text-sm">{example.value}</td>
                    <td className="px-4 py-2 text-right">
                      <Button
                        className={`${button} whitespace-nowrap`}
                        aria-label={`${t.open}: ${t.examples[example.id]}`}
                        onPress={() => {
                          show(example)
                          tool.current?.scrollIntoView()
                        }}
                      >
                        {t.open}
                      </Button>
                    </td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          <p className="mt-4 max-w-3xl">{t.tableNote}</p>
        </section>
        <div className="mt-14 grid gap-12 lg:grid-cols-2">
          <section className="min-w-0">
            <h2 className="text-2xl font-bold">{t.ciHeading}</h2>
            <p className="mt-2">{t.ciLead}</p>
            <pre
              data-scroll-x
              className="mt-4 overflow-x-auto rounded-lg border border-line bg-card p-4 font-mono text-[0.9375rem]"
            >
              {COMMAND}
            </pre>
            <ul className="mt-4 space-y-1">
              <li>
                <Link
                  href={`${REPOSITORY}/blob/master/docs/distribution.md`}
                  className="underline underline-offset-4"
                >
                  {t.ciLinks.action}
                </Link>
              </li>
              <li>
                <Link
                  href={`${REPOSITORY}/blob/master/docs/openapi.md`}
                  className="underline underline-offset-4"
                >
                  {t.ciLinks.openapi}
                </Link>
              </li>
            </ul>
          </section>
          <section className="min-w-0">
            <h2 className="text-2xl font-bold">{t.limitsHeading}</h2>
            <ul className="mt-2 list-disc space-y-2 pl-5">
              {t.limits.map((limit) => (
                <li key={limit}>{limit}</li>
              ))}
            </ul>
            <p className="mt-4">{t.proof}</p>
            <p className="mt-4">
              <Link
                href={`${REPOSITORY}#supported-subset`}
                className="underline underline-offset-4"
              >
                {t.limitsLink}
              </Link>
            </p>
          </section>
        </div>
        <AdSlot label={t.adLabel} />
      </main>
      <Footer t={t} />
    </>
  )
}
