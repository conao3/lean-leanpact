import SchemaFits.Cli

open SchemaFits.Cli

def version : String := "0.1.0"

def usage : String :=
  "usage: schemafits check [--json] OLD.json NEW.json\n" ++
  "\n" ++
  "Checks that every JSON instance accepted by OLD is accepted by NEW.\n" ++
  "\n" ++
  "exit status:\n" ++
  "  0  compatible    (proved for the supported JSON Schema 2020-12 subset)\n" ++
  "  1  incompatible  (a counterexample accepted by OLD and rejected by NEW is printed)\n" ++
  "  2  unknown       (unsupported keywords, or no proof and no counterexample found)\n" ++
  "  3  error         (bad arguments, unreadable file, invalid JSON or invalid schema)\n" ++
  "\n" ++
  "options:\n" ++
  "  --json     print one JSON object on stdout\n" ++
  "  --help     show this help\n" ++
  "  --version  show the version\n"

def emit (asJson : Bool) (o : Outcome) : IO UInt32 := do
  if asJson then
    IO.println o.toJson.compress
  else if o.status == .error then
    IO.eprintln o.toText
  else
    IO.println o.toText
  pure o.status.exitCode

def readText (label path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"{label}: cannot read {path}: {e}")

def runCheckFiles (asJson : Bool) (oldPath newPath : String) : IO UInt32 := do
  match ← readText "old" oldPath with
  | .error e => emit asJson { status := .error, message := e }
  | .ok oldText =>
    match ← readText "new" newPath with
    | .error e => emit asJson { status := .error, message := e }
    | .ok newText => emit asJson (runCheck oldText newText)

def runValidateFiles (asJson : Bool) (schemaPath instancePath : String) : IO UInt32 := do
  match ← readText "schema" schemaPath with
  | .error e => emit asJson { status := .error, message := e }
  | .ok schemaText =>
    match ← readText "instance" instancePath with
    | .error e => emit asJson { status := .error, message := e }
    | .ok instanceText => emit asJson (runValidate schemaText instanceText)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] => IO.print usage; pure 0
  | ["--version"] => IO.println s!"schemafits {version}"; pure 0
  | "check" :: rest =>
    let asJson := rest.contains "--json"
    match rest.filter (· != "--json") with
    | [oldPath, newPath] =>
      if oldPath.startsWith "-" || newPath.startsWith "-" then
        emit asJson { status := .error, message := s!"unknown option\n{usage}" }
      else
        runCheckFiles asJson oldPath newPath
    | _ => emit asJson { status := .error, message := s!"expected two schema files\n{usage}" }
  | "validate" :: rest =>
    let asJson := rest.contains "--json"
    match rest.filter (· != "--json") with
    | [schemaPath, instancePath] =>
      if schemaPath.startsWith "-" || instancePath.startsWith "-" then
        emit asJson { status := .error, message := s!"unknown option\n{usage}" }
      else
        runValidateFiles asJson schemaPath instancePath
    | _ => emit asJson { status := .error, message := s!"expected schema and instance files\n{usage}" }
  | _ => IO.eprint usage; pure 3
