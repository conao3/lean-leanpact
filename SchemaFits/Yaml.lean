import Lean.Data.Json

/-!
A deliberately small YAML 1.2 reader for OpenAPI. Only complete, unambiguous
single-line scalar and block constructs are translated. Everything else fails;
there is no line-skipping or best-effort fallback.
-/
namespace SchemaFits.Yaml
open Lean

private structure Line where
  row : Nat
  indent : Nat
  body : String
  deriving Inhabited

private def trim (s : String) := s.trimAscii.toString

private def err (n : Nat) (s : String) : Except String α :=
  .error s!"YAML line {n}: {s}"

/-- Strip comments only at a separation boundary outside quotes. -/
private def uncomment (s : String) : String := Id.run do
  let mut acc := ""
  let mut quote : Option Char := none
  let mut escaped := false
  let mut space := true
  for c in s.toList do
    if quote.isNone && c == '#' && space then break
    acc := acc.push c
    if escaped then escaped := false
    else if quote == some '"' && c == '\\' then escaped := true
    else if quote == some c then quote := none
    else if quote.isNone && (c == '"' || c == '\'') then quote := some c
    space := c == ' '
  return acc

private def singleQuoted (s : String) : Option String := do
  if s.length < 2 || !s.endsWith "'" then none else
  let rec loop : List Char → Option (List Char)
    | [] => some []
    | '\'' :: '\'' :: tl => (('\'' :: ·) <$> loop tl)
    | '\'' :: _ => none
    | c :: tl => ((c :: ·) <$> loop tl)
  return String.ofList (← loop ((s.drop 1).dropEnd 1 |>.toString.toList))

private def bare (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || " _-./{}+$".toList.contains c) &&
    !(["+", "-", "?", ":", "!", "&", "*", "#", "{", "}", "[", "]", ",", "|", ">", "%", "@", "`", "."].any (fun x => s.startsWith x))

/-- Reject duplicate keys (including differently escaped spellings) before the
standard JSON decoder collapses a map. The decoder still checks all syntax. -/
def checkJsonKeys (s : String) : Except String Unit := do
  let mut stack : List (Std.HashSet String) := []
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut raw := ""
  let mut last : Option String := none
  for c in s.toList do
    if quoted then
      raw := raw.push c
      if escaped then escaped := false
      else if c.toNat == 92 then escaped := true
      else if c == '"' then quoted := false; last := some raw
    else if c.isWhitespace then continue
    else if c == '"' then quoted := true; raw := String.singleton c; last := none
    else
      if c == ':' then
        if let some key := last then
          if let h :: tl := stack then
            let .ok (.str k) := Json.parse key | throw "invalid JSON key"
            if h.contains k then throw s!"duplicate JSON key '{k}'"
            stack := h.insert k :: tl
      else if c == '{' then stack := (∅ : Std.HashSet String) :: stack
      else if c == '}' then
        if let _ :: tl := stack then stack := tl
      if c == '{' || c == '[' then
        depth := depth + 1
        if depth > 128 then throw "document nesting exceeds 128 levels"
      else if c == '}' || c == ']' then depth := depth - 1
      last := none
  return ()

private def scalar (s : String) (n : Nat) : Except String Json := do
  if s.startsWith "'" then
    let some v := singleQuoted s | err n "unsupported single-quoted scalar"
    return .str v
  if s.startsWith "\"" || s.startsWith "[" || s.startsWith "{" then
    if let .error msg := checkJsonKeys s then err n msg
    if s.contains "\\\\/" then err n "JSON-only escaped slash in YAML flow value"
    match Json.parse s with
    | .ok j => return j
    | .error _ =>
      -- Common single-level YAML flow sequences of plain string field names.
      if s.startsWith "[" && s.endsWith "]" then
        let fields := ((s.drop 1).dropEnd 1).toString.splitOn "," |>.map trim
        if fields.all (fun k => (k.toList.head?.any Char.isAlpha) &&
              k.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') &&
              !(["true","false","null","yes","no","on","off","y","n"].contains k.toLower)) then
          return .arr (fields.toArray.map Json.str)
      err n "flow collections must use JSON syntax, or a list of plain string names"
  else if s == "true" || s == "false" || s == "null" || s.toList.head?.any (fun c => c.isDigit || c == '-') then
    if s.startsWith "3.1." || s.startsWith "3.0." then
      if (s.splitOn ".").length == 3 && (s.splitOn ".").all (fun x => !x.isEmpty && x.toList.all Char.isDigit) then return .str s
    match Json.parse s with
    | .ok j => return j
    | .error _ => err n "quote ambiguous numbers, dates, versions, or other scalars"
  else
    if !bare s || (["true","false","null","yes","no","on","off","y","n"].contains s.toLower) then
      err n "unsupported or ambiguous plain scalar; quote it explicitly"
    else return .str s

private def kv (s : String) (n : Nat) : Except String (String × String) := do
  let parts := s.splitOn ":"
  if parts.length < 2 then err n "expected a mapping entry"
  let k := trim (parts.headD "")
  let tail := String.intercalate ":" (parts.drop 1)
  if !tail.isEmpty && !tail.startsWith " " then err n "expected a space after the mapping colon"
  let key ← scalar k n
  let .str key := key | err n "mapping keys must be strings (quote numeric status codes)"
  return (key, trim tail)

private def addPair (n : Nat) (pairs : List (String × Json)) (k : String) (v : Json) :
    Except String (List (String × Json)) :=
  if pairs.any (fun p => p.1 == k) then err n s!"duplicate key '{k}'"
  else .ok ((k, v) :: pairs)

private def dash (s : String) := s == "-" || s.startsWith "- "

private partial def block (lines : Array Line) (i depth : Nat) : Except String (Json × Nat) := do
  let some first := lines[i]? | err 1 "expected an indented block"
  if depth > 96 then err first.row "nesting limit exceeded"
  let base := first.indent
  let seq := dash first.body
  let mut j := i
  let mut items := #[]
  let mut pairs : List (String × Json) := []
  while j < lines.size do
    let line := lines[j]!
    if line.indent < base then break
    if line.indent != base || seq != dash line.body then err line.row "unexpected indentation or mixed block types"
    j := j + 1
    if seq then
      let body := trim (line.body.drop 1).toString
      if body.isEmpty then
        let some next := lines[j]? | err line.row "expected nested sequence item"
        if next.indent <= base then err next.row "expected indented sequence item"
        let (v, stop) ← block lines j (depth+1)
        items := items.push v
        j := stop
      else if !body.startsWith "{" && !body.startsWith "[" && (body.contains ": " || body.endsWith ":") then
        -- Compact mapping: the first key begins exactly two spaces after '-'.
        if !line.body.startsWith "- " || line.body.startsWith "-  " then err line.row "unsupported compact mapping indentation"
        let (k, tail) ← kv body line.row
        let mut v := Json.null
        if !tail.isEmpty then v ← scalar tail line.row
        else if let some next := lines[j]? then
          if next.indent > base + 2 then
            let (child, stop) ← block lines j (depth+1)
            v := child; j := stop
        let mut obj := [(k,v)]
        if let some next := lines[j]? then
          if next.indent > base then
            if next.indent != base+2 then err next.row "misaligned compact mapping"
            let (rest, stop) ← block lines j (depth+1)
            let .obj m := rest | err next.row "expected mapping keys"
            for (key,val) in m.toList do obj ← addPair next.row obj key val
            j := stop
        items := items.push (Json.mkObj obj)
      else items := items.push (← scalar body line.row)
    else
      let (k, tail) ← kv line.body line.row
      let mut v := Json.null
      if !tail.isEmpty then v ← scalar tail line.row
      else if let some next := lines[j]? then
        if next.indent > base then
          let (child, stop) ← block lines j (depth+1)
          v := child; j := stop
      pairs ← addPair line.row pairs k v
  return (if seq then Json.arr items else Json.mkObj pairs, j)

/-- Parse the supported block subset; rejected syntax must not yield a verdict. -/
def parse (s : String) : Except String Json := do
  let mut ls := #[]
  let mut n := 0
  let mut ended := false
  let mut started := false
  for raw in s.splitOn "\n" do
    n := n + 1
    let raw := (raw.dropEnd (if raw.endsWith "\r" then 1 else 0)).toString
    if raw.toList.any (fun c => c.toNat < 32) then err n "control characters are not supported"
    let line := uncomment raw
    let t := trim line
    if t.isEmpty then continue
    if ended then err n "multiple documents are not supported"
    if line == "---" && !started then started := true; continue
    if line == "..." then ended := true; continue
    started := true
    let indent := (line.toList.takeWhile (· == ' ')).length
    ls := ls.push {row := n, indent, body := t}
  if ls.isEmpty then err 1 "empty document"
  let (v, stop) ← block ls 0 0
  if stop != ls.size then err ls[stop]!.row "trailing YAML content"
  return v

end SchemaFits.Yaml
