import { useEffect, useRef } from "react"
import { ADSENSE_CLIENT, ADSENSE_SLOT } from "./seo.ts"

declare global {
  interface Window {
    adsbygoogle?: unknown[]
  }
}

export function AdSlot({
  label,
  client = ADSENSE_CLIENT,
  slot = ADSENSE_SLOT,
}: {
  label: string
  client?: string
  slot?: string
}) {
  const pushed = useRef(false)
  useEffect(() => {
    if (!client || !slot || pushed.current) return
    pushed.current = true
    try {
      ;(window.adsbygoogle = window.adsbygoogle || []).push({})
    } catch {
      // Keep the page usable when an ad blocker or script prevents filling the slot.
    }
  }, [client, slot])
  if (!client || !slot) return null
  return (
    <aside aria-label={label} className="mt-12 rounded-2xl border border-line bg-card p-4">
      <p className="mb-2 text-xs text-mute">{label}</p>
      <ins
        className="adsbygoogle block min-h-[250px] overflow-hidden md:min-h-[280px]"
        style={{ display: "block" }}
        data-ad-client={client}
        data-ad-slot={slot}
        data-ad-format="auto"
        data-full-width-responsive="true"
      />
    </aside>
  )
}
