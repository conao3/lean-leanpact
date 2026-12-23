import {
  Check,
  CircleCheck,
  CircleHelp,
  CircleX,
  Copy as CopyIcon,
  LoaderCircle,
} from "lucide-react"
import { useState } from "react"
import { Button } from "react-aria-components"
import type { Copy } from "./copy.ts"
import type { Diagnostic, Outcome, Report, Verdict } from "./report.ts"

export type Status = "done" | "running" | "failed" | "tooLong"

const tones: Record<Verdict, { icon: typeof Check; className: string }> = {
  compatible: { icon: CircleCheck, className: "border-good bg-good-bg text-good" },
  incompatible: { icon: CircleX, className: "border-bad bg-bad-bg text-bad" },
  unknown: { icon: CircleHelp, className: "border-open bg-open-bg text-open" },
  error: { icon: CircleHelp, className: "border-open bg-open-bg text-open" },
}

export const button =
  "inline-flex min-h-9 cursor-pointer items-center gap-1.5 rounded-md border border-line bg-card px-3 text-[0.9375rem] text-ink hover:border-forest"

function Value({ text, t }: { text: string; t: Copy }) {
  const [copied, setCopied] = useState(false)
  return (
    <div className="mt-3 flex items-start gap-2 rounded-md border border-line bg-card p-2 pl-4 text-ink">
      <pre
        data-value
        className="max-h-64 min-w-0 flex-1 overflow-auto py-1.5 font-mono text-[0.9375rem]"
      >
        {text}
      </pre>
      <Button
        className={button}
        onPress={async () => {
          await navigator.clipboard.writeText(text)
          setCopied(true)
        }}
      >
        {copied ? <Check size={16} aria-hidden /> : <CopyIcon size={16} aria-hidden />}
        {copied ? t.copied : t.copy}
      </Button>
    </div>
  )
}

function Rule({ diagnostic, t }: { diagnostic: Diagnostic; t: Copy }) {
  const { schemaPointer, instancePointer, expectedText, actualText, precise } = diagnostic
  if (!precise || schemaPointer === null) return null
  const rows = [
    [t.rule, schemaPointer],
    [t.expected, expectedText],
    [t.at, instancePointer || t.root],
    [t.actual, actualText],
  ] as const
  return (
    <dl className="mt-3 grid gap-x-8 gap-y-2 text-sm text-ink md:grid-cols-2">
      {rows.map(([label, value]) => (
        <div key={label} className="flex min-w-0 gap-3">
          <dt className="shrink-0 text-mute">{label}</dt>
          <dd className="max-h-24 min-w-0 overflow-auto font-mono break-all">{value}</dd>
        </div>
      ))}
    </dl>
  )
}

function Undecided({ outcome, t }: { outcome: Outcome; t: Copy }) {
  const { reasonCode, unsupported } = outcome
  const items = [
    ...(unsupported?.old ?? []).map((item) => `${t.before}: ${item}`),
    ...(unsupported?.new ?? []).map((item) => `${t.after}: ${item}`),
  ]
  return (
    <>
      <p>{reasonCode && t.reasonCode[reasonCode]}</p>
      {items.length > 0 && (
        <ul className="mt-2 list-disc pl-5 font-mono text-sm break-all">
          {items.map((item) => (
            <li key={item}>{item}</li>
          ))}
        </ul>
      )}
    </>
  )
}

function Notice({
  title,
  text,
  onRetry,
  t,
}: {
  title: string
  text: string
  onRetry?: () => void
  t: Copy
}) {
  return (
    <div data-verdict="none" className={`rounded-lg border p-5 ${tones.unknown.className}`}>
      <h3 className="text-2xl font-semibold">{title}</h3>
      <p className="mt-1 text-ink">{text}</p>
      {onRetry && (
        <Button className={`${button} mt-3`} onPress={onRetry}>
          {t.retry}
        </Button>
      )}
    </div>
  )
}

type Props = { report: Report; status: Status; onRetry: () => void; t: Copy }

export function Result({ report, status, onRetry, t }: Props) {
  if (status === "failed")
    return <Notice title={t.failed} text={t.failedHint} onRetry={onRetry} t={t} />
  if (status === "tooLong") return <Notice title={t.verdict.error} text={t.tooLong} t={t} />
  const { change, forward, reverse } = report
  const running = status === "running"
  const { icon: Icon, className } = tones[forward.result]
  return (
    <div data-verdict={running ? "running" : forward.result} aria-busy={running}>
      <div
        className={`rounded-lg border p-5 ${running ? "border-line bg-card text-mute" : className}`}
      >
        <h3 role="status" className="flex items-center gap-2 text-2xl font-semibold">
          {running ? (
            <LoaderCircle size={26} aria-hidden className="motion-safe:animate-spin" />
          ) : (
            <Icon size={26} aria-hidden />
          )}
          {running ? t.running : t.verdict[forward.result]}
        </h3>
        <div className={running ? "invisible" : "mt-1 text-ink"}>
          <p>{t.forward[forward.result]}</p>
          {forward.result === "error" && (
            <p className="font-mono text-sm break-all">{forward.message}</p>
          )}
          {forward.result === "unknown" && <Undecided outcome={forward} t={t} />}
          {forward.counterexampleText !== undefined && (
            <Value key={forward.counterexampleText} text={forward.counterexampleText} t={t} />
          )}
          {forward.diagnostic && <Rule diagnostic={forward.diagnostic} t={t} />}
        </div>
      </div>
      {forward.result !== "error" && !running && (
        <div
          data-reverse={reverse.result}
          className="mt-3 rounded-lg border border-line bg-card p-5"
        >
          <div className="flex flex-wrap items-baseline justify-between gap-x-4">
            <h3 className="font-semibold">{t.reverseHeading}</h3>
            <p data-change={change} className="text-sm text-mute">
              {t.change[change]}
            </p>
          </div>
          <p>{t.reverse[reverse.result]}</p>
          {reverse.counterexampleText !== undefined && (
            <Value key={reverse.counterexampleText} text={reverse.counterexampleText} t={t} />
          )}
          <p className="mt-2 text-sm text-mute">{t.reverseNote}</p>
        </div>
      )}
    </div>
  )
}
