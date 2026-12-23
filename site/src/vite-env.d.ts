declare module "*.css"
declare module "*/engine.mjs" {
  type Engine = {
    ccall: (name: "diff", returns: "string", types: ["string"], args: [string]) => string
  }
  export default function create(options?: { locateFile?: () => string }): Promise<Engine>
}
