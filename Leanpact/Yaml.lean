import Lean.Data.Json

/-!
A deliberately small YAML 1.2 reader for OpenAPI. Only complete, unambiguous
single-line scalar and block constructs are translated. Everything else fails;
there is no line-skipping or best-effort fallback.
-/
namespace Leanpact.Yaml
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

/-- Error returned by `checkJsonKeys`: distinguishes nesting-depth resource limits
from malformed or duplicate JSON keys. -/
inductive JsonKeyError where
  | depthLimit (msg : String)
  | invalid (msg : String)

/-- Reject duplicate keys (including differently escaped spellings) before the
standard JSON decoder collapses a map. The decoder still checks all syntax. -/
def checkJsonKeys (s : String) (maxDepth : Nat := 128) : Except JsonKeyError Unit := do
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
            let .ok (.str k) := Json.parse key | throw (.invalid "invalid JSON key")
            if h.contains k then throw (.invalid s!"duplicate JSON key '{k}'")
            stack := h.insert k :: tl
      else if c == '{' then stack := (∅ : Std.HashSet String) :: stack
      else if c == '}' then
        if let _ :: tl := stack then stack := tl
      if c == '{' || c == '[' then
        depth := depth + 1
        if depth > maxDepth then throw (.depthLimit s!"document nesting exceeds {maxDepth} levels")
      else if c == '}' || c == ']' then depth := depth - 1
      last := none
  return ()

private def maxDecimalExponent : Nat := 10000

private def sanitizeScalarExponent (s : String) : Option String := Id.run do
  let mut acc : List Char := []
  let mut cs := s.toList
  let mut afterDigit := false
  let mut found := false
  while !cs.isEmpty do
    let c := cs.head!
    let rest := cs.tail!
    if afterDigit && (c == 'e' || c == 'E') then
      let (signChars, rest1) :=
        match rest with
        | '+' :: r => (['+'], r)
        | '-' :: r => (['-'], r)
        | r => ([], r)
      let digs := rest1.takeWhile Char.isDigit
      let rest2 := rest1.drop digs.length
      if digs.isEmpty then
        acc := signChars.reverse ++ (c :: acc)
        cs := rest2
      else
        let trimmed := digs.dropWhile (fun d => d == '0')
        let tooBig :=
          trimmed.length > 5 ||
          match (String.ofList trimmed).toNat? with
          | some k => k > maxDecimalExponent
          | none => !trimmed.isEmpty
        if tooBig then
          acc := '0' :: (signChars.reverse ++ (c :: acc))
          found := true
        else
          acc := digs.reverse ++ signChars.reverse ++ (c :: acc)
        cs := rest2
      afterDigit := false
    else
      acc := c :: acc
      cs := rest
      afterDigit := c.isDigit
  return if found then some (String.ofList acc.reverse) else none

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
    match sanitizeScalarExponent s with
    | some sanitized =>
      match Json.parse sanitized with
      | .ok _ => err n "number exponent exceeds limit"
      | .error _ => err n "quote ambiguous numbers, dates, versions, or other scalars"
    | none =>
      match Json.parse s with
      | .ok j => return j
      | .error _ => err n "quote ambiguous numbers, dates, versions, or other scalars"
  else
    if !bare s || (["true","false","null","yes","no","on","off","y","n"].contains s.toLower) then
      err n "unsupported or ambiguous plain scalar; quote it explicitly"
    else return .str s

/-- Split at the first `:` outside single or double quotes. -/
private def splitKeyValue (s : String) : Option (String × String) := Id.run do
  let mut pre : List Char := []
  let mut rest := s.toList
  let mut quote : Option Char := none
  let mut escaped := false
  while !rest.isEmpty do
    let c := rest.head!
    let tail := rest.tail!
    if quote.isSome then
      pre := c :: pre
      rest := tail
      if escaped then
        escaped := false
      else if quote == some '"' && c == '\\' then
        escaped := true
      else if quote == some '\'' && c == '\'' then
        match tail with
        | '\'' :: tail2 =>
          pre := '\'' :: pre
          rest := tail2
        | _ => quote := none
      else if quote == some c then
        quote := none
    else if c == '"' || c == '\'' then
      quote := some c
      pre := c :: pre
      rest := tail
    else if c == ':' then
      return some (String.ofList pre.reverse, String.ofList tail)
    else
      pre := c :: pre
      rest := tail
  return none

private def isMappingEntry (s : String) : Bool :=
  match splitKeyValue s with
  | some (_, tail) => tail.isEmpty || tail.startsWith " "
  | none => false

private def kv (s : String) (n : Nat) : Except String (String × String) := do
  let some (rawKey, tail) := splitKeyValue s | err n "expected a mapping entry"
  let k := trim rawKey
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
private def scalar (s : String) (n : Nat) (depth : Nat := 0) (fuel : Nat := 97) : Except String Json :=
  match fuel with
  | 0 => err n "flow nesting limit exceeded"
  | fuel' + 1 => do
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
        let v ← scalar (trim value) n (depth + 1) fuel'
        pairs ← addPair n pairs name v
      else
        items := items.push (← scalar item n (depth + 1) fuel')
    return if mapping then Json.mkObj pairs else Json.arr items

private def dash (s : String) := s == "-" || s.startsWith "- "

private def block (lines : Array Line) (i : Nat) (fuel : Nat := 97) : Except String (Json × Nat) :=
  match fuel with
  | 0 =>
    let row := (lines[i]?.map (fun l => l.row)).getD 1
    err row "nesting limit exceeded"
  | fuel' + 1 => do
    let some first := lines[i]? | err 1 "expected an indented block"
    let base := first.indent
    let seq := dash first.body
    let mut j := i
    let mut items := #[]
    let mut pairs : List (String × Json) := []
    let mut keys : Std.HashSet String := {}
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
          let (v, stop) ← block lines j fuel'
          items := items.push v
          j := stop
        else if !body.startsWith "{" && !body.startsWith "[" && !body.startsWith "\"" && !body.startsWith "'" && isMappingEntry body then
          -- Compact mapping: the first key begins exactly two spaces after '-'.
          if !line.body.startsWith "- " || line.body.startsWith "-  " then err line.row "unsupported compact mapping indentation"
          let (k, tail) ← kv body line.row
          let mut v := Json.null
          if !tail.isEmpty then v ← scalar tail line.row
          else if let some next := lines[j]? then
            if next.indent > base + 2 then
              let (child, stop) ← block lines j fuel'
              v := child; j := stop
          let mut obj := [(k,v)]
          if let some next := lines[j]? then
            if next.indent > base then
              if next.indent != base+2 then err next.row "misaligned compact mapping"
              let (rest, stop) ← block lines j fuel'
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
            let (child, stop) ← block lines j fuel'
            v := child; j := stop
        if keys.contains k then err line.row s!"duplicate key '{k}'"
        keys := keys.insert k
        pairs := (k, v) :: pairs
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
    let indent := (line.toList.takeWhile (fun c => c == ' ')).length
    ls := ls.push {row := n, indent, body := t}
  if ls.isEmpty then err 1 "empty document"
  if ls.size == 1 && (ls[0]!.body.startsWith "{" || ls[0]!.body.startsWith "[") then
    return ← scalar ls[0]!.body ls[0]!.row 0
  let (v, stop) ← block ls 0
  if stop != ls.size then err ls[stop]!.row "trailing YAML content"
  return v

end Leanpact.Yaml
