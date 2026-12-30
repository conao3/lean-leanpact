import { ArrowUpRight, BookOpen, Briefcase, GitPullRequest, LayoutGrid } from "lucide-react"
import type { ReactNode } from "react"
import { Link } from "react-aria-components"
import icon from "./assets/icon.jpg"
import type { Copy } from "./copy.ts"
import { REPOSITORY } from "./seo.ts"

export function GithubIcon({ size }: { size: number }) {
  return (
    <svg width={size} height={size} viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">
      <path d="M12 .5a11.5 11.5 0 0 0-3.64 22.41c.58.1.79-.25.79-.56v-2c-3.2.7-3.88-1.37-3.88-1.37-.53-1.34-1.29-1.7-1.29-1.7-1.05-.72.08-.7.08-.7 1.16.08 1.77 1.19 1.77 1.19 1.03 1.77 2.71 1.26 3.37.96.1-.75.4-1.26.73-1.55-2.55-.29-5.24-1.28-5.24-5.68 0-1.26.45-2.28 1.19-3.09-.12-.29-.52-1.46.11-3.05 0 0 .97-.31 3.17 1.18a11 11 0 0 1 5.77 0c2.2-1.49 3.17-1.18 3.17-1.18.63 1.59.23 2.76.11 3.05.74.81 1.19 1.83 1.19 3.09 0 4.41-2.69 5.39-5.26 5.67.41.36.78 1.06.78 2.14v3.17c0 .31.21.67.8.56A11.5 11.5 0 0 0 12 .5Z" />
    </svg>
  )
}

function XIcon() {
  return (
    <svg width={13} height={13} viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">
      <path d="M17.75 3h3.07l-6.7 7.66L22 21h-6.17l-4.83-6.32L5.47 21H2.4l7.17-8.2L2 3h6.33l4.37 5.77L17.75 3Zm-1.08 16.17h1.7L7.4 4.74H5.58l11.09 14.43Z" />
    </svg>
  )
}

function Pill({ href, icon: mark, children }: { href: string; icon: ReactNode; children: string }) {
  return (
    <Link
      href={href}
      className="inline-flex items-center gap-1.5 rounded-full border border-line bg-card px-3 py-1 text-sm hover:border-forest"
    >
      {mark}
      {children}
    </Link>
  )
}

export function Footer({ t }: { t: Copy }) {
  const f = t.footer
  return (
    <footer className="mt-16 border-t border-line bg-sunken">
      <div className="mx-auto grid max-w-6xl gap-8 px-4 py-10 md:px-8 lg:grid-cols-[5fr_4fr]">
        <div>
          <div className="flex items-start gap-3">
            <img src={icon} alt="" width={40} height={40} loading="lazy" className="rounded-full" />
            <div>
              <p className="font-semibold">conao3</p>
              <p className="text-sm text-mute">{f.bio}</p>
            </div>
          </div>
          <nav aria-label={f.nav} className="mt-4 flex flex-wrap gap-2">
            <Pill href="https://s.conao3.com/" icon={<BookOpen size={14} aria-hidden />}>
              {f.blog}
            </Pill>
            <Pill href={f.portfolioHref} icon={<Briefcase size={14} aria-hidden />}>
              {f.portfolio}
            </Pill>
            <Pill href="https://s.conao3.com/sites/" icon={<LayoutGrid size={14} aria-hidden />}>
              {f.tools}
            </Pill>
            <Pill href={f.contributionsHref} icon={<GitPullRequest size={14} aria-hidden />}>
              {f.contributions}
            </Pill>
            <Pill href="https://github.com/conao3" icon={<GithubIcon size={14} />}>
              GitHub
            </Pill>
            <Pill href="https://x.com/conao_3" icon={<XIcon />}>
              X (@conao_3)
            </Pill>
          </nav>
        </div>
        <div>
          <Link
            href={f.articleHref}
            className="font-semibold underline decoration-line underline-offset-4 hover:decoration-ink"
          >
            {f.article}
            <ArrowUpRight size={16} aria-hidden className="ml-1 inline" />
          </Link>
          <p className="mt-1 text-sm text-mute">{f.articleSummary}</p>
          <ul className="mt-4 flex flex-wrap gap-x-5 gap-y-1 text-sm text-mute">
            <li>
              <Link href={REPOSITORY} className="underline underline-offset-2 hover:text-ink">
                conao3/lean-leanpact (Apache-2.0)
              </Link>
            </li>
            <li>
              <Link
                href="https://json-schema.org/draft/2020-12"
                className="underline underline-offset-2 hover:text-ink"
              >
                {f.spec}
              </Link>
            </li>
            <li>
              <Link href={f.privacyHref} className="underline underline-offset-2 hover:text-ink">
                {f.privacy}
              </Link>
            </li>
          </ul>
        </div>
      </div>
    </footer>
  )
}
