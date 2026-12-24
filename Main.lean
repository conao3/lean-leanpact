import Leanpact.OpenApi
import Leanpact.Diff

open Leanpact.Cli

def version : String := "0.2.1"

def usage : String :=
  "usage:\n" ++
  "  leanpact check [--json] [--registry FILE] [--] OLD.json NEW.json\n" ++
  "  leanpact diff [--json] [--registry FILE] [--] OLD.json NEW.json\n" ++
  "  leanpact openapi [--json] [--] OLD NEW\n" ++
  "  leanpact validate [--json] [--registry FILE] [--] SCHEMA.json INSTANCE.json\n" ++
  "\n" ++
  "Checks that every JSON instance accepted by OLD is accepted by NEW, or\n" ++
  "directly validates INSTANCE against SCHEMA using the verified validator.\n" ++
  "\n" ++
  "diff checks both directions. It exits 0 for equivalence and 1 for any proved change.\n" ++
  "openapi compares OpenAPI 3.0.x or 3.1.x JSON or YAML contracts (requests old to new,\n" ++
  "responses new to old).\n" ++
  "\n" ++
  "exit status:\n" ++
  "  0  compatible / valid     (proved for the supported JSON Schema 2020-12 subset)\n" ++
  "  1  incompatible / invalid (a counterexample is printed for check)\n" ++
  "  2  unknown                (unsupported keywords, or no proof and no counterexample found)\n" ++
  "  3  error                  (bad arguments, unreadable file, invalid JSON or invalid schema)\n" ++
  "\n" ++
  "options:\n" ++
  "  --json            print one JSON object on stdout\n" ++
  "  --registry FILE   offline JSON object mapping external URIs to schemas\n" ++
  "                    (check, diff, validate; no network)\n" ++
  "  -h, --help        show this help\n" ++
  "  -V, --version     show the version\n"

/-- Print an outcome. `toJson` gives the JSON structure of the selected command. -/
def emit (asJson : Bool) (o : Outcome) (toJson : Outcome → Lean.Json := Outcome.toJson) :
    IO UInt32 := do
  if asJson then
    IO.println (toJson o).compress
  else if o.status == .error then
    IO.eprintln o.toText
  else
    IO.println o.toText
  pure o.status.exitCode

def diffJson (o : Outcome) : Lean.Json := (DiffReport.ofOutcome o).toJson

def openApiJson (o : Outcome) : Lean.Json := (Leanpact.OpenApi.Report.ofOutcome o).toJson

def maxInputBytes : Nat := 16 * 1024 * 1024

def readText (label path : String) : IO (Except String String) := do
  try
    let fp : System.FilePath := path
    let md ← fp.metadata
    if md.type != .file then
      return .error s!"{label}: {path} is not a regular file"
    let declaredSize := md.byteSize.toNat
    if declaredSize > maxInputBytes then
      return .error s!"{label}: {path} exceeds 16 MiB input limit"
    let h ← IO.FS.Handle.mk fp .read
    let firstCap := min (declaredSize + 1) (maxInputBytes + 1)
    let mut acc ← h.read (USize.ofNat firstCap)
    if acc.size > maxInputBytes then
      return .error s!"{label}: {path} exceeds 16 MiB input limit"
    if acc.size == firstCap then
      repeat
        let chunk ← h.read 65536
        if chunk.isEmpty then break
        acc := acc ++ chunk
        if acc.size > maxInputBytes then
          return .error s!"{label}: {path} exceeds 16 MiB input limit"
    match String.fromUTF8? acc with
    | some s => return .ok s
    | none => return .error s!"{label}: {path} is not valid UTF-8"
  catch e =>
    return .error s!"{label}: cannot read {path}: {e}"

private structure ParsedArgs where
  showHelp : Bool := false
  asJson : Bool := false
  registryPath : Option String := none
  positional : List String := []

private def flagsBeforeDashDash (args : List String) : List String :=
  args.takeWhile (fun a => a != "--")

private def parseFlags (args : List String) : Except String ParsedArgs :=
  if (flagsBeforeDashDash args).any (fun a => a == "--help" || a == "-h") then
    .ok { showHelp := true }
  else
    go args {}
where
  go : List String → ParsedArgs → Except String ParsedArgs
    | [], acc => .ok acc
    | "--" :: rest, acc => .ok { acc with positional := acc.positional ++ rest }
    | "--json" :: rest, acc => go rest { acc with asJson := true }
    | "--registry" :: path :: rest, acc =>
      if path.isEmpty || path.startsWith "-" then
        .error s!"--registry requires a file path\n{usage}"
      else if acc.registryPath.isSome then
        .error s!"duplicate --registry option\n{usage}"
      else
        go rest { acc with registryPath := some path }
    | ["--registry"], _ => .error s!"--registry requires a file path\n{usage}"
    | a :: rest, acc =>
      if a.startsWith "--registry=" then
        let path := (a.drop "--registry=".length).toString
        if path.isEmpty then
          .error s!"--registry requires a file path\n{usage}"
        else if acc.registryPath.isSome then
          .error s!"duplicate --registry option\n{usage}"
        else
          go rest { acc with registryPath := some path }
      else if a.startsWith "-" then
        .error s!"unknown option '{a}'\n{usage}"
      else
        go rest { acc with positional := acc.positional ++ [a] }

def loadRegistryFile (path? : Option String) :
    IO (Except String (List (String × Lean.Json) × Array String)) := do
  match path? with
  | none => pure (.ok ([], #[]))
  | some path =>
    match ← readText "registry" path with
    | .error e => pure (.error e)
    | .ok text => pure (parseRegistry text)

def runCheckFiles (asJson both : Bool) (regPath? : Option String) (oldPath newPath : String) : IO UInt32 := do
  let stop (o : Outcome) := emit asJson o (if both then diffJson else Outcome.toJson)
  match ← loadRegistryFile regPath? with
  | .error e => stop { status := .error, message := e }
  | .ok (reg, regUnsup) =>
    if !regUnsup.isEmpty then stop (registryLimit regUnsup)
    else
      match ← readText "old" oldPath with
      | .error e => stop { status := .error, message := e }
      | .ok oldText =>
        match ← readText "new" newPath with
        | .error e => stop { status := .error, message := e }
        | .ok newText =>
          if both then
            let r := runDiffWith reg oldText newText
            if asJson then IO.println r.toJson.compress
            else if r.status == .error then IO.eprintln r.toText
            else IO.println r.toText
            pure r.status.exitCode
          else emit asJson (runCheckWith reg oldText newText)

def runValidateFiles (asJson : Bool) (regPath? : Option String) (schemaPath instancePath : String) :
    IO UInt32 := do
  match ← loadRegistryFile regPath? with
  | .error e => emit asJson { status := .error, message := e }
  | .ok (reg, regUnsup) =>
    if !regUnsup.isEmpty then emit asJson (registryLimit regUnsup)
    else
      match ← readText "schema" schemaPath with
      | .error e => emit asJson { status := .error, message := e }
      | .ok schemaText =>
        match ← readText "instance" instancePath with
        | .error e => emit asJson { status := .error, message := e }
        | .ok instanceText => emit asJson (runValidateWith reg schemaText instanceText)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] => IO.print usage; pure 0
  | ["--version"] | ["-V"] => IO.println s!"leanpact {version}"; pure 0
  | ("check" :: rest) | ("diff" :: rest) =>
    let both := args.head? == some "diff"
    let toJson := if both then diffJson else Outcome.toJson
    let asJsonFallback := (flagsBeforeDashDash rest).contains "--json"
    match parseFlags rest with
    | .error e => emit asJsonFallback { status := .error, message := e } toJson
    | .ok parsed =>
      if parsed.showHelp then
        IO.print usage
        pure 0
      else
        match parsed.positional with
        | [oldPath, newPath] => runCheckFiles parsed.asJson both parsed.registryPath oldPath newPath
        | _ => emit parsed.asJson { status := .error, message := s!"expected two schema files\n{usage}" } toJson
  | "openapi" :: rest =>
    let asJsonFallback := (flagsBeforeDashDash rest).contains "--json"
    match parseFlags rest with
    | .error e => emit asJsonFallback {status := .error, message := e} openApiJson
    | .ok cfg =>
      if cfg.showHelp then
        IO.print usage
        return 0
      if cfg.registryPath.isSome then
        return ← emit cfg.asJson {status := .error, message := "--registry is not supported for openapi"} openApiJson
      match cfg.positional with
      | [oldFile,newFile] =>
        match ← readText "old" oldFile, ← readText "new" newFile with
        | .ok a, .ok b =>
          let r := Leanpact.OpenApi.run a b
          if cfg.asJson then IO.println r.toJson.compress
          else if r.status == .error then IO.eprintln r.toText
          else IO.println r.toText
          return r.status.exitCode
        | .error e, _ | _, .error e => emit cfg.asJson {status := .error, message := e} openApiJson
      | _ => emit cfg.asJson {status := .error, message := s!"expected two OpenAPI documents\n{usage}"} openApiJson
  | "validate" :: rest =>
    let asJsonFallback := (flagsBeforeDashDash rest).contains "--json"
    match parseFlags rest with
    | .error e => emit asJsonFallback { status := .error, message := e }
    | .ok parsed =>
      if parsed.showHelp then
        IO.print usage
        pure 0
      else
        match parsed.positional with
        | [schemaPath, instancePath] =>
          runValidateFiles parsed.asJson parsed.registryPath schemaPath instancePath
        | _ => emit parsed.asJson { status := .error, message := s!"expected schema and instance files\n{usage}" }
  | [] => IO.eprint usage; pure 3
  | _ =>
    let flags := flagsBeforeDashDash args
    let asJson := flags.contains "--json"
    let nonJson := flags.filter (fun a => a != "--json")
    let msg :=
      match nonJson.head? with
      | none => s!"missing command\n{usage}"
      | some tok =>
        if tok.startsWith "-" then s!"unknown option '{tok}'\n{usage}"
        else s!"unknown command '{tok}'\n{usage}"
    emit asJson { status := .error, message := msg }
