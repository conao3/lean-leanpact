import { StrictMode } from "react"
import { createRoot, hydrateRoot } from "react-dom/client"
import { App } from "./App.tsx"
import { parseLang } from "./seo.ts"
import "./style.css"

const root = document.getElementById("root")
if (!root) throw new Error("#root is missing")
const app = (
  <StrictMode>
    <App lang={parseLang(location.pathname)} />
  </StrictMode>
)
if (root.hasChildNodes()) hydrateRoot(root, app)
else createRoot(root).render(app)
