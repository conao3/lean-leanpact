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
  guard (s.length >= 2 && s.endsWith "'")
  let mut out := ""
  let mut apostrophe := false
  for c in ((s.drop 1).dropEnd 1).toString.toList do
    if apostrophe then
      guard (c == '\'')
      out := out.push c
      apostrophe := false
    else if c == '\'' then apostrophe := true
    else out := out.push c
  guard (!apostrophe)
  return out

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

private def atom (s : String) (n : Nat) : Except String Json := do
  if s.startsWith "'" then
    let some v := singleQuoted s | err n "unsupported single-quoted scalar"
    return .str v
  if s.startsWith "\"" then
    match Json.parse s with
    | .ok (.str v) => return .str v
    | _ => err n "unsupported double-quoted scalar"
  else if ["1XX","2XX","3XX","4XX","5XX"].contains s then return .str s
  else if s == "true" || s == "false" || s == "null" || s.toList.head?.any (fun c => c.isDigit || c == '-') then
    -- A three-component version cannot be a YAML numeric scalar.
    let parts := s.splitOn "."
    if parts.length == 3 && parts.all (fun x => !x.isEmpty && x.toList.all Char.isDigit) then return .str s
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
  let key ← atom k n
  let .str key := key | err n "mapping keys must be strings (quote numeric status codes)"
  return (key, trim tail)

private def addPair (n : Nat) (pairs : List (String × Json)) (k : String) (v : Json) :
    Except String (List (String × Json)) :=
  if pairs.any (fun p => p.1 == k) then err n s!"duplicate key '{k}'"
  else .ok ((k, v) :: pairs)

/-- Split one flow level. Quoted commas, quotes escaped with a backslash
inside double quotes, doubled apostrophes and nested collections stay intact.
Check the closing delimiters even if the outer collection looks complete. -/
private def splitFlow (s : String) (sep : Char) (n depth : Nat) : Except String (Array String) := do
  let mut result := #[]
  let mut buf := ""
  let mut stack : List Char := []
  let mut quote : Option Char := none
  let mut escaped := false
  for c in s.toList do
    if quote.isSome then
      if escaped then escaped := false
      else if quote == some '"' && c == '\\' then escaped := true
      else if quote == some c then quote := none
    else if c == '"' || c == '\'' then quote := some c
    else if c == '{' || c == '[' then
      stack := (if c == '{' then '}' else ']') :: stack
      if stack.length + depth > 96 then err n "flow nesting limit exceeded"
    else if c == '}' || c == ']' then
      let closer :: tl := stack | err n "unexpected closing delimiter"
      if c != closer then err n "mismatched flow delimiters"
      stack := tl
    else if c == sep && stack.isEmpty then
      result := result.push buf
      buf := ""
      continue
    buf := buf.push c
  if quote.isSome || !stack.isEmpty then err n "unterminated flow collection or quote"
  return result.push buf

/-- Single-line flow maps and lists. Quoted scalars are decoded independently,
so a quoted key and its bare equivalent cannot silently override each other. -/
private partial def scalar (s : String) (n : Nat) (depth : Nat := 0) : Except String Json := do
  if depth > 96 then err n "flow nesting limit exceeded"
  let mapping := s.startsWith "{"
  if !mapping && !s.startsWith "[" then
    if depth > 0 && !s.startsWith "'" && !s.startsWith "\"" && (s.contains '{' || s.contains '}') then
      err n "quote braces in flow scalars"
    return ← atom s n
  if !(if mapping then s.endsWith "}" else s.endsWith "]") then err n "missing flow closing delimiter"
  let body := trim ((s.drop 1).dropEnd 1).toString
  if body.isEmpty then return if mapping then Json.mkObj [] else .arr #[]
  let mut items := #[]
  let mut pairs := []
  for raw in ← splitFlow body ',' n (depth + 1) do
    let item := trim raw
    if item.isEmpty then err n "empty flow entry"
    if mapping then
      let #[key, value] ← splitFlow item ':' n (depth + 1) | err n "expected one key and value per flow entry"
      let k := trim key
      if !value.startsWith " " && !k.startsWith "\"" && !k.startsWith "'" then
        err n "plain flow keys require a space after the colon"
      if !k.startsWith "'" && !k.startsWith "\"" && (k.contains '{' || k.contains '}') then
        err n "quote braces in flow keys"
      let .str name ← atom k n | err n "flow keys must be strings"
      let v ← scalar (trim value) n (depth + 1)
      pairs ← addPair n pairs name v
    else
      items := items.push (← scalar item n (depth + 1))
  return if mapping then Json.mkObj pairs else Json.arr items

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
