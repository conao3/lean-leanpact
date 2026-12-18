import Lean.Data.Json
import SchemaFits.Check

/-!
# JSON and JSON Schema front end (unverified boundary)

This file converts parsed JSON (`Lean.Json`) into the verified model and back.
It is **not** covered by the main theorems: the theorems speak about
`SchemaFits.Schema` and `SchemaFits.JVal`, and this file is trusted to map JSON
Schema 2020-12 documents onto them faithfully. The CLI tests and the
cross-check against an independent validator exercise this boundary.

The translation is conservative: any keyword or feature it does not understand
(such as `$dynamicRef`/`$dynamicAnchor`, unsupported ECMA-262 regex constructs
like lookaround or backreferences, external remote `$ref`, cyclic `$ref`, `$ref`
crossing nested `$id` resource boundaries, or depth/expansion-budget limits) is
reported as unsupported, and the CLI then answers `unknown` (exit code 2)
instead of silently ignoring it. Malformed JSON Schema syntax is reported as an
error (exit code 3).
-/

open Lean

namespace SchemaFits.JsonFront

/-- Maximum decimal exponent allowed when converting between JSON numbers and `Rat`
to prevent out-of-memory blowups on extreme exponents. -/
def maxDecimalExponent : Nat := 10000

/-- Maximum recursion / `$ref` expansion depth when parsing a JSON Schema. -/
def maxSchemaDepth : Nat := 64

/-- Maximum total schema-node / `$ref` expansions allowed when parsing a single
JSON Schema document (guards against exponential shared-`$ref` DAG blowups). -/
def maxSchemaNodes : Nat := 4096

/-- Scan raw JSON text (respecting string literals and escapes) for any numeric
token whose exponent magnitude exceeds `maxDecimalExponent` (both huge positive
exponents like `1e10001` and huge negative exponents like `1e-10001`).
Returns `some sanitized` (with over-limit exponents replaced by `0` so the
caller can still distinguish syntactically valid JSON from malformed JSON) when
an extreme exponent is detected before `Lean.Json.parse` runs, or `none` when all
exponents are within `maxDecimalExponent`. -/
def sanitizeExtremeExponents (text : String) : Option String :=
  let rec isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
  let rec go : Nat → List Char → Bool → Bool → List Char → Bool → Option String
    | 0, _, _, _, _, _ => none
    | _, [], _, _, acc, found =>
      if found then some (String.ofList acc.reverse) else none
    | fuel + 1, '"' :: rest, false, _, acc, found =>
      go fuel rest true false ('"' :: acc) found
    | fuel + 1, '\\' :: c :: rest, true, _, acc, found =>
      go fuel rest true false (c :: '\\' :: acc) found
    | fuel + 1, '"' :: rest, true, _, acc, found =>
      go fuel rest false false ('"' :: acc) found
    | fuel + 1, c :: rest, true, _, acc, found =>
      go fuel rest true false (c :: acc) found
    | fuel + 1, c :: rest, false, afterNum, acc, found =>
      if afterNum && (c == 'e' || c == 'E') then
        let (signChars, rest1) :=
          match rest with
          | '+' :: r => (['+'], r)
          | '-' :: r => (['-'], r)
          | r => ([], r)
        let digs := rest1.takeWhile isDigit
        let rest2 := rest1.drop digs.length
        if digs.isEmpty then
          go fuel rest2 false false (signChars.reverse ++ (c :: acc)) found
        else
          let trimmed := digs.dropWhile (· == '0')
          let tooBig :=
            trimmed.length > 5 ||
            match (String.ofList trimmed).toNat? with
            | some n => n > maxDecimalExponent
            | none => !trimmed.isEmpty
          if tooBig then
            go fuel rest2 false false ('0' :: (signChars.reverse ++ (c :: acc))) true
          else
            go fuel rest2 false false (digs.reverse ++ signChars.reverse ++ (c :: acc)) found
      else
        let nextAfterNum := isDigit c
        go fuel rest false nextAfterNum (c :: acc) found
  let cs := text.toList
  go (cs.length + 1) cs false false [] false

/-- Check whether a parsed `Json` value exceeds nesting depth `limit` without
converting numbers to `Rat`. -/
def jsonDepthExceeded : Nat → Json → Bool
  | 0, _ => true
  | fuel + 1, .arr xs => xs.any (jsonDepthExceeded fuel)
  | fuel + 1, .obj kvs => kvs.toList.any (fun p => jsonDepthExceeded fuel p.2)
  | _ + 1, _ => false

/-- Strip all factors of `p` from `n`, returning `(count, remainder)`. -/
def stripFactor (p : Nat) (n : Nat) : Nat × Nat :=
  let rec go (fuel : Nat) (acc : Nat) (cur : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (acc, cur)
    | fuel' + 1 =>
      if p > 1 && cur > 0 && cur % p == 0 then go fuel' (acc + 1) (cur / p)
      else (acc, cur)
  go (Nat.log2 n + 1) 0 n

/-- The exact value of a JSON number. Returns `none` if the exponent exceeds
`maxDecimalExponent` (to guard against resource exhaustion). -/
def ratOfJsonNumber? (n : JsonNumber) : Option Rat :=
  if n.exponent > maxDecimalExponent then none
  else some ((n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat))

/-- The exact value of a JSON number (for bounded exponents). -/
def ratOfJsonNumber (n : JsonNumber) : Rat :=
  (n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat)

/-- A JSON number for a rational, if it has a finite decimal expansion within
`maxDecimalExponent`. -/
def jsonNumberOfRat (q : Rat) : Option JsonNumber :=
  let (c2, r1) := stripFactor 2 q.den
  let (c5, r2) := stripFactor 5 r1
  if r2 != 1 then none
  else
    let e := max c2 c5
    if e > maxDecimalExponent then none
    else
      let scale := 10 ^ e
      some { mantissa := q.num * ((scale / q.den : Nat) : Int), exponent := e }

/-- Convert parsed JSON into the model. `fuel` bounds the nesting depth. -/
def toJVal : Nat → Json → Except String JVal
  | 0, _ => throw "JSON nesting is too deep"
  | fuel + 1, j =>
    match j with
    | .null => pure .null
    | .bool b => pure (.bool b)
    | .num n =>
      match ratOfJsonNumber? n with
      | some q => pure (.num q)
      | none => throw s!"JSON number exponent {n.exponent} exceeds limit {maxDecimalExponent}"
    | .str s => pure (.str s)
    | .arr xs => JVal.arr <$> xs.toList.mapM (toJVal fuel)
    | .obj kvs => JVal.obj <$> kvs.toList.mapM (fun p => do pure (p.1, ← toJVal fuel p.2))

mutual
  /-- Convert a model value back to JSON. Fails only for numbers without a
  finite decimal expansion. -/
  def ofJVal : JVal → Option Json
    | .null => some .null
    | .bool b => some (.bool b)
    | .num q => (jsonNumberOfRat q).map Json.num
    | .str s => some (.str s)
    | .arr xs => (fun ys => Json.arr ys.toArray) <$> ofJVals xs
    | .obj kvs => Json.mkObj <$> ofMembers kvs

  /-- Convert a list of values. -/
  def ofJVals : List JVal → Option (List Json)
    | [] => some []
    | x :: xs => do pure ((← ofJVal x) :: (← ofJVals xs))

  /-- Convert a list of members. -/
  def ofMembers : List (String × JVal) → Option (List (String × Json))
    | [] => some []
    | (k, x) :: xs => do pure ((k, ← ofJVal x) :: (← ofMembers xs))
end

/-- Parser state tracking unsupported keyword paths and the remaining total
schema-node expansion budget. -/
structure ParseState where
  unsupported : Array String := #[]
  budget : Nat := maxSchemaNodes

/-- The schema parser's monad: errors are invalid input, the state collects
the JSON Pointers (with reasons) of unsupported keywords/features and enforces
the total expansion budget. -/
abbrev P := StateT ParseState (Except String)

/-- Record an unsupported keyword or feature. -/
def unsupported (path : String) : P Unit :=
  modify fun st => { st with unsupported := st.unsupported.push path }

/-- Escape a JSON Pointer reference token (RFC 6901). -/
def escapeToken (s : String) : String :=
  (s.replace "~" "~0").replace "/" "~1"

/-- Decode a single hex digit. -/
private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Percent-decode a URI fragment component (for RFC 6901 URI fragment JSON Pointers). -/
def percentDecode (s : String) : Option String :=
  go s.toList []
where
  go : List Char → List UInt8 → Option String
    | [], acc => String.fromUTF8? (ByteArray.mk acc.reverse.toArray)
    | '%' :: h1 :: h2 :: rest, acc =>
      match hexVal h1, hexVal h2 with
      | some v1, some v2 => go rest (UInt8.ofNat (v1 * 16 + v2) :: acc)
      | _, _ => none
    | '%' :: _, _ => none
    | c :: rest, acc =>
      let bytes := (String.singleton c).toUTF8.toList.reverse
      go rest (bytes ++ acc)

/-- Unescape a JSON Pointer reference token (RFC 6901: `~1` -> `/`, `~0` -> `~`). -/
def unescapeToken (s : String) : Option String :=
  go s.toList []
where
  go : List Char → List Char → Option String
    | [], acc => some (String.ofList acc.reverse)
    | '~' :: '1' :: rest, acc => go rest ('/' :: acc)
    | '~' :: '0' :: rest, acc => go rest ('~' :: acc)
    | '~' :: _, _ => none
    | c :: rest, acc => go rest (c :: acc)

/-- Result of resolving a local JSON Pointer inside a schema resource root. -/
inductive PointerResult where
  | notFound
  | crossedIdBoundary
  | found (target : Json)

/-- Whether a JSON object node declares a nested `$id` resource. -/
def hasNestedId : Json → Bool
  | .obj kvs => (kvs.get? "$id").isSome
  | _ => false

/-- Resolve a local JSON Pointer (`""` or `"/a/b/0"`) inside `resourceRoot`,
conservatively reporting `.crossedIdBoundary` if any traversed or target node
beyond `resourceRoot` declares a nested `$id`. -/
def resolvePointerChecked (resourceRoot : Json) (ptr : String) : PointerResult :=
  if ptr.isEmpty then .found resourceRoot
  else if !ptr.startsWith "/" then .notFound
  else
    let rawTokens := (ptr.drop 1).toString.splitOn "/"
    go resourceRoot rawTokens
where
  go (cur : Json) : List String → PointerResult
    | [] => .found cur
    | rawTok :: rest =>
      match unescapeToken rawTok with
      | none => .notFound
      | some tok =>
        let next? : Option Json :=
          match cur with
          | .obj kvs => kvs.get? tok
          | .arr xs =>
            if tok == "0" then xs[0]?
            else if tok.startsWith "0" then none
            else
              match tok.toNat? with
              | some idx => xs[idx]?
              | none => none
          | _ => none
        match next? with
        | none => .notFound
        | some nxt =>
          if hasNestedId nxt then .crossedIdBoundary
          else go nxt rest

/-- Keywords that carry no validation meaning in JSON Schema 2020-12
(annotations, metadata, and definition containers). `$id` is handled explicitly
for resource scoping; `$anchor`/`$dynamicAnchor`/`$dynamicRef` are reported as
unsupported rather than ignored. -/
def annotationKeywords : List String :=
  ["$comment", "$defs", "definitions", "title", "description",
   "default", "examples", "deprecated", "readOnly", "writeOnly", "format",
   "contentEncoding", "contentMediaType", "contentSchema"]

/-- The meta-schema URIs accepted in `$schema`. -/
def draft2020 : List String :=
  ["https://json-schema.org/draft/2020-12/schema", "https://json-schema.org/draft/2020-12/schema#"]

/-- The kinds named by one `type` entry. -/
def kindsOfName (path : String) : String → P Kinds
  | "null" => pure { Kinds.none with null := true }
  | "boolean" => pure { Kinds.none with bool := true }
  | "integer" => pure { Kinds.none with int := true }
  | "number" => pure { Kinds.none with int := true, frac := true }
  | "string" => pure { Kinds.none with str := true }
  | "array" => pure { Kinds.none with arr := true }
  | "object" => pure { Kinds.none with obj := true }
  | other => throw s!"{path}: unknown type name '{other}'"

/-- Union of two `Kinds` bitsets. -/
def kindsUnion (a b : Kinds) : Kinds :=
  ⟨a.null || b.null, a.bool || b.bool, a.int || b.int, a.frac || b.frac,
   a.str || b.str, a.arr || b.arr, a.obj || b.obj⟩

/-- Parse a `type` value (string or non-empty array of unique strings). -/
def parseType (path : String) : Json → P Kinds
  | .str s => kindsOfName path s
  | .arr xs => do
    if xs.isEmpty then throw s!"{path}: empty type array"
    let mut k := Kinds.none
    let mut seen : List String := []
    for x in xs do
      match x with
      | .str s =>
        if seen.contains s then throw s!"{path}: duplicate type entry '{s}'"
        seen := s :: seen
        k := kindsUnion k (← kindsOfName path s)
      | _ => throw s!"{path}: type array elements must be strings"
    pure k
  | _ => throw s!"{path}: expected a type name or an array of type names"

/-- Parse a JSON number as an exact `Rat`, guarding against huge exponents. -/
def parseNum (path : String) : Json → P Rat
  | .num n =>
    match ratOfJsonNumber? n with
    | some q => pure q
    | none => do
      unsupported s!"{path} (exponent {n.exponent} exceeds limit {maxDecimalExponent})"
      pure 0
  | _ => throw s!"{path}: expected a number"

/-- Parse a non-negative integer keyword (`minLength`, `maxItems`, `minContains`, ...). -/
def parseNat (path : String) : Json → P Nat
  | .num n => do
    let q ← parseNum path (.num n)
    if q.den != 1 || q.num < 0 then
      throw s!"{path}: expected a non-negative integer"
    pure q.num.toNat
  | _ => throw s!"{path}: expected a non-negative integer"

/-- Stronger of two lower bounds (used when both `minimum` and `exclusiveMinimum`
appear in the same schema object). -/
def strongerLower (a b : Bound) : Bound :=
  if a.val < b.val then b
  else if b.val < a.val then a
  else ⟨a.val, a.excl || b.excl⟩

/-- Stronger of two upper bounds. -/
def strongerUpper (a b : Bound) : Bound :=
  if b.val < a.val then b
  else if a.val < b.val then a
  else ⟨a.val, a.excl || b.excl⟩

/-- Try to convert a JSON value to a `Prim` (returns `none` for arrays and objects). -/
def parsePrim? (path : String) : Json → P (Option Prim)
  | .null => pure (some .null)
  | .bool b => pure (some (.bool b))
  | .num n => do
    let q ← parseNum path (.num n)
    pure (some (.num q))
  | .str s => pure (some (.str s))
  | .arr _ | .obj _ => pure none

/-- Find all subschema objects in `root` that declare `"$anchor": target`
within the same JSON Schema resource (never crossing a nested `$id` boundary
and only traversing schema-valued keywords). -/
def findLocalAnchors (fuel : Nat) (isRoot : Bool) (target : String) (j : Json) : List Json :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match j with
    | .obj kvs =>
      if !isRoot && hasNestedId j then []
      else
        let here :=
          match kvs.get? "$anchor" with
          | some (.str a) => if a == target then [j] else []
          | _ => []
        let sub := kvs.toList.flatMap fun (k, v) =>
          match k with
          | "$defs" | "definitions" | "properties" | "patternProperties" | "dependentSchemas" =>
            match v with
            | .obj m => m.toList.flatMap fun (_, sv) => findLocalAnchors fuel' false target sv
            | _ => []
          | "allOf" | "anyOf" | "oneOf" | "prefixItems" =>
            match v with
            | .arr xs => xs.toList.flatMap (findLocalAnchors fuel' false target)
            | _ => []
          | "items" | "additionalProperties" | "contains" | "propertyNames"
          | "unevaluatedProperties" | "unevaluatedItems"
          | "not" | "if" | "then" | "else" =>
            findLocalAnchors fuel' false target v
          | _ => []
        here ++ sub
    | _ => []

/-- Convert a JSON value into `JVal` inside `P`, reporting extreme exponents or
excessive nesting as `unsupported` (`unknown`) instead of malformed input. -/
def parseJValP (path : String) (j : Json) : P JVal :=
  go maxSchemaDepth j
where
  go : Nat → Json → P JVal
    | 0, _ => do
      unsupported s!"{path} (value nesting depth exceeds limit {maxSchemaDepth})"
      pure .null
    | fuel + 1, j =>
      match j with
      | .null => pure .null
      | .bool b => pure (.bool b)
      | .num n => do
        let q ← parseNum path (.num n)
        pure (.num q)
      | .str s => pure (.str s)
      | .arr xs => JVal.arr <$> xs.toList.mapM (go fuel)
      | .obj kvs => JVal.obj <$> kvs.toList.mapM (fun p => do pure (p.1, ← go fuel p.2))

/-- Parse `required` or one `dependentRequired` entry: an array of unique strings. -/
def parseStringArray (path : String) : Json → P (List String)
  | .arr xs => do
    let mut out : List String := []
    for x in xs do
      match x with
      | .str s =>
        if out.contains s then throw s!"{path}: duplicate entry '{s}'"
        out := out ++ [s]
      | _ => throw s!"{path}: elements must be strings"
    pure out
  | _ => throw s!"{path}: expected an array of strings"

/-- Minimal RFC 3986 URI components (without fragment) for in-document `$id` / `$ref` resolution. -/
private structure ParsedUri where
  scheme : Option String
  authority : Option String
  path : String
  query : Option String

private def isSchemeChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c == '+' || c == '-' || c == '.'

private def splitFirstChar (s : String) (sep : Char) : String × Option String :=
  match s.toList.span (· != sep) with
  | (_, []) => (s, none)
  | (pre, _ :: post) => (String.ofList pre, some (String.ofList post))

private def parseUriNoFrag (s : String) : ParsedUri :=
  let (beforeQ, query) := splitFirstChar s '?'
  let (scheme, afterScheme) :=
    match beforeQ.toList with
    | c :: rest =>
      if c.isAlpha then
        let (scRest, tail) := rest.span isSchemeChar
        match tail with
        | ':' :: after => (some (String.ofList (c :: scRest)), String.ofList after)
        | _ => (none, beforeQ)
      else (none, beforeQ)
    | [] => (none, beforeQ)
  let (authority, path) :=
    if afterScheme.startsWith "//" then
      let rest := (afterScheme.drop 2).toString
      let (auth, pathTail) := rest.toList.span (· != '/')
      (some (String.ofList auth), String.ofList pathTail)
    else
      (none, afterScheme)
  { scheme, authority, path, query }

/-- RFC 3986 Section 5.2.4 `remove_dot_segments` (fuel-bounded). -/
private def removeDotSegments (p : String) : String :=
  go (p.length + 2) p ""
where
  dropLastSegment (out : String) : String :=
    let rev := out.toList.reverse
    match rev.dropWhile (· != '/') with
    | [] => ""
    | _ :: rest => String.ofList rest.reverse
  go : Nat → String → String → String
    | 0, _, out => out
    | fuel + 1, inp, out =>
      if inp.isEmpty then out
      else if inp.startsWith "../" then
        go fuel (inp.drop 3).toString out
      else if inp.startsWith "./" then
        go fuel (inp.drop 2).toString out
      else if inp.startsWith "/./" then
        go fuel ("/" ++ (inp.drop 3).toString) out
      else if inp == "/." then
        go fuel "/" out
      else if inp.startsWith "/../" then
        go fuel ("/" ++ (inp.drop 4).toString) (dropLastSegment out)
      else if inp == "/.." then
        go fuel "/" (dropLastSegment out)
      else if inp == "." || inp == ".." then
        go fuel "" out
      else
        let (seg, rest) :=
          if inp.startsWith "/" then
            let (s, r) := (inp.drop 1).toString.toList.span (· != '/')
            ("/" ++ String.ofList s, String.ofList r)
          else
            let (s, r) := inp.toList.span (· != '/')
            (String.ofList s, String.ofList r)
        go fuel rest (out ++ seg)

private def mergeUriPath (baseAuth : Option String) (basePath refPath : String) : String :=
  if baseAuth.isSome && basePath.isEmpty then
    "/" ++ refPath
  else
    let rev := basePath.toList.reverse
    match rev.dropWhile (· != '/') with
    | [] => refPath
    | '/' :: rest => String.ofList ('/' :: rest).reverse ++ refPath
    | _ => refPath

private def recomposeUri (u : ParsedUri) : String :=
  (u.scheme.map (· ++ ":")).getD "" ++
  (u.authority.map ("//" ++ ·)).getD "" ++
  u.path ++
  (u.query.map ("?" ++ ·)).getD ""

/-- RFC 3986 Section 5.2.2 reference resolution (ignoring fragments). -/
private def resolveUri (baseUri refUri : String) : String :=
  let r := parseUriNoFrag refUri
  if r.scheme.isSome then
    let normPath :=
      if r.authority.isSome || r.path.startsWith "/" then removeDotSegments r.path
      else r.path
    recomposeUri { r with path := normPath }
  else if baseUri.isEmpty then
    recomposeUri r
  else
    let b := parseUriNoFrag baseUri
    if r.authority.isSome then
      recomposeUri { scheme := b.scheme, authority := r.authority, path := removeDotSegments r.path, query := r.query }
    else if r.path.isEmpty then
      recomposeUri {
        scheme := b.scheme, authority := b.authority, path := b.path,
        query := if r.query.isSome then r.query else b.query
      }
    else if r.path.startsWith "/" then
      recomposeUri { scheme := b.scheme, authority := b.authority, path := removeDotSegments r.path, query := r.query }
    else
      recomposeUri {
        scheme := b.scheme, authority := b.authority,
        path := removeDotSegments (mergeUriPath b.authority b.path r.path),
        query := r.query
      }

/-- Collect all embedded `$id` schema resources inside a JSON Schema 2020-12 document,
traversing only schema-valued keywords (never `const`/`enum`/`default`/`examples`). -/
private def collectResources (fuel : Nat) (baseUri : String) (path : String) (j : Json) :
    List (String × Json × String) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match j with
    | .obj kvs =>
      let (curUri, here) :=
        match kvs.get? "$id" with
        | some (.str idStr) =>
          if (idStr.splitOn "#").length > 1 then (baseUri, [])
          else
            let resolved := resolveUri baseUri idStr
            (resolved, [(resolved, j, path)])
        | _ => (baseUri, [])
      let sub := kvs.toList.flatMap fun (k, v) =>
        let p := s!"{path}/{escapeToken k}"
        match k with
        | "$defs" | "definitions" | "properties" | "patternProperties" | "dependentSchemas" =>
          match v with
          | .obj m => m.toList.flatMap fun (sk, sv) =>
              collectResources fuel' curUri s!"{p}/{escapeToken sk}" sv
          | _ => []
        | "allOf" | "anyOf" | "oneOf" | "prefixItems" =>
          match v with
          | .arr xs =>
            xs.toList.zipIdx.flatMap fun (sv, idx) =>
              collectResources fuel' curUri s!"{p}/{idx}" sv
          | _ => []
        | "items" | "additionalProperties" | "contains" | "propertyNames"
        | "unevaluatedProperties" | "unevaluatedItems"
        | "not" | "if" | "then" | "else" =>
          collectResources fuel' curUri p v
        | _ => []
      here ++ sub
    | _ => []

/-- Parse a JSON Schema 2020-12 document recursively with resource-scoped local `$ref`
resolution (including in-document `$id` embedded resources) and a total schema-node
expansion budget. -/
def parseSchemaRec (fuel : Nat) (resources : List (String × Json × String))
    (resourceRoot : Json) (resourceBaseUri : String) (resourcePath : String)
    (visiting : List (String × String)) (path : String) (j : Json) :
    P Schema := do
  let st ← get
  if st.budget == 0 then
    unsupported s!"{path} (schema expansion budget {maxSchemaNodes} exceeded)"
    return Schema.top
  set { st with budget := st.budget - 1 }
  match fuel with
  | 0 =>
    unsupported s!"{path} (schema depth or $ref expansion limit {maxSchemaDepth} exceeded)"
    pure Schema.top
  | fuel' + 1 =>
    match j with
    | .bool true => pure Schema.top
    | .bool false => pure Schema.bot
    | .obj kvs =>
      -- In JSON Schema 2020-12, any subschema object with `$id` establishes a new
      -- schema resource root and base URI for `$ref` resolution inside it.
      let mut curRoot := resourceRoot
      let mut curBaseUri := resourceBaseUri
      let mut curResPath := resourcePath
      match kvs.get? "$id" with
      | none => pure ()
      | some (.str idStr) =>
        if (idStr.splitOn "#").length > 1 then
          unsupported s!"{path}/$id ($id with URI fragment '{idStr}' not supported)"
        else
          curRoot := j
          curBaseUri := resolveUri resourceBaseUri idStr
          curResPath := path
      | some _ => throw s!"{path}/$id: expected a string"

      -- Check `$ref` first; in JSON Schema 2020-12 sibling keywords apply alongside `$ref`.
      let mut refSchema : Option Schema := none
      match kvs.get? "$ref" with
      | none => pure ()
      | some (.str refStr) =>
        let (uriPart, fragOpt) := splitFirstChar refStr '#'
        let frag := fragOpt.getD ""
        let targetResource? : Option (Json × String × String) :=
          if uriPart.isEmpty then
            some (curRoot, curBaseUri, curResPath)
          else
            let resolvedUri := resolveUri curBaseUri uriPart
            match resources.filter (fun r => r.1 == resolvedUri) with
            | [(_, rJson, rPath)] => some (rJson, resolvedUri, rPath)
            | _ => none
        match targetResource? with
        | none =>
          unsupported s!"{path}/$ref (non-local $ref '{refStr}')"
        | some (tRoot, tBaseUri, tResPath) =>
          match percentDecode frag with
          | none => throw s!"{path}/$ref: invalid percent-encoding in '{refStr}'"
          | some decoded =>
            let visitKey := (tResPath, decoded)
            if visiting.contains visitKey then
              unsupported s!"{path}/$ref (cyclic $ref '{refStr}')"
            else if !decoded.isEmpty && !decoded.startsWith "/" then
              -- Local `$anchor` reference `#name` within the target `$id` resource.
              match findLocalAnchors maxSchemaDepth true decoded tRoot with
              | [target] =>
                let targetPath := s!"{tResPath}#{decoded}"
                let rs ← parseSchemaRec fuel' resources tRoot tBaseUri tResPath
                  (visitKey :: visiting) targetPath target
                refSchema := some rs
              | [] =>
                unsupported s!"{path}/$ref (unresolved local anchor '{refStr}')"
              | _ =>
                unsupported s!"{path}/$ref (ambiguous local anchor '{refStr}')"
            else
              match resolvePointerChecked tRoot decoded with
              | .notFound => throw s!"{path}/$ref: unresolved JSON Pointer '{refStr}'"
              | .crossedIdBoundary =>
                unsupported s!"{path}/$ref (crosses nested $id resource boundary '{refStr}')"
              | .found target =>
                let targetPath := if decoded.isEmpty then tResPath else s!"{tResPath}{decoded}"
                let rs ← parseSchemaRec fuel' resources tRoot tBaseUri tResPath
                  (visitKey :: visiting) targetPath target
                refSchema := some rs
      | some _ => throw s!"{path}/$ref: expected a string"

      let recParse (subPath : String) (subJ : Json) : P Schema :=
        parseSchemaRec fuel' resources curRoot curBaseUri curResPath visiting subPath subJ

      let mut types : Kinds := {}
      let mut lower : Option Bound := none
      let mut upper : Option Bound := none
      let mut minLength : Option Nat := none
      let mut maxLength : Option Nat := none
      let mut minItems : Option Nat := none
      let mut maxItems : Option Nat := none
      let mut primEnum : Option (List Prim) := none
      let mut enumAny : Option (List JVal) := none
      let mut extraConstraints : List Schema := []
      let mut mult : Option Rat := none
      let mut pref : List Schema := []
      let mut items : Option Schema := none
      let mut uniq : Bool := false
      let mut containsSchema : Option Schema := none
      let mut minContains : Option Nat := none
      let mut maxContains : Option Nat := none
      let mut props : List (String × Schema) := []
      let mut req : List String := []
      let mut add : Option Schema := none
      let mut minP : Option Nat := none
      let mut maxP : Option Nat := none
      let mut pnames : Option Schema := none
      let mut depReq : List (String × List String) := []
      let mut depSch : List (String × Schema) := []
      let mut ifS : Option Schema := none
      let mut thenS : Option Schema := none
      let mut elseS : Option Schema := none
      let mut patPropsList : List (Regex × Schema) := []
      let mut unevalPropsS : Option Schema := none
      let mut unevalItemsS : Option Schema := none
      let mut hasAtomConstraint : Bool := false

      for (k, v) in kvs.toList do
        let p := s!"{path}/{escapeToken k}"
        match k with
        | "$ref" | "$id" => pure ()
        | "$anchor" =>
          match v with
          | .str _ => pure ()
          | _ => throw s!"{p}: expected a string"
        | "$schema" =>
          match v with
          | .str u => if !draft2020.contains u then unsupported s!"{p} (draft '{u}')"
          | _ => throw s!"{p}: expected a string"
        | "type" =>
          types ← parseType p v
          hasAtomConstraint := true
        | "minimum" =>
          let b : Bound := ⟨← parseNum p v, false⟩
          lower := some (match lower with | none => b | some a => strongerLower a b)
          hasAtomConstraint := true
        | "exclusiveMinimum" =>
          let b : Bound := ⟨← parseNum p v, true⟩
          lower := some (match lower with | none => b | some a => strongerLower a b)
          hasAtomConstraint := true
        | "maximum" =>
          let b : Bound := ⟨← parseNum p v, false⟩
          upper := some (match upper with | none => b | some a => strongerUpper a b)
          hasAtomConstraint := true
        | "exclusiveMaximum" =>
          let b : Bound := ⟨← parseNum p v, true⟩
          upper := some (match upper with | none => b | some a => strongerUpper a b)
          hasAtomConstraint := true
        | "multipleOf" =>
          let m ← parseNum p v
          if !(0 < m) then throw s!"{p}: multipleOf must be strictly positive"
          mult := some m
          hasAtomConstraint := true
        | "minLength" =>
          minLength := some (← parseNat p v)
          hasAtomConstraint := true
        | "maxLength" =>
          maxLength := some (← parseNat p v)
          hasAtomConstraint := true
        | "minItems" =>
          minItems := some (← parseNat p v)
          hasAtomConstraint := true
        | "maxItems" =>
          maxItems := some (← parseNat p v)
          hasAtomConstraint := true
        | "uniqueItems" =>
          match v with
          | .bool b => uniq := b; hasAtomConstraint := true
          | _ => throw s!"{p}: expected a boolean"
        | "prefixItems" =>
          match v with
          | .arr xs =>
            if xs.isEmpty then throw s!"{p}: prefixItems must be non-empty"
            let mut ps : List Schema := []
            for idx in [:xs.size] do
              let s ← recParse s!"{p}/{idx}" xs[idx]!
              ps := ps ++ [s]
            pref := ps
            hasAtomConstraint := true
          | _ => throw s!"{p}: expected an array of schemas"
        | "items" =>
          match v with
          | .arr _ => unsupported s!"{p} (draft-07 array items not supported; use prefixItems)"
          | _ =>
            items := some (← recParse p v)
            hasAtomConstraint := true
        | "contains" =>
          containsSchema := some (← recParse p v)
          hasAtomConstraint := true
        | "minContains" =>
          minContains := some (← parseNat p v)
        | "maxContains" =>
          maxContains := some (← parseNat p v)
        | "enum" =>
          match v with
          | .arr xs =>
            if xs.isEmpty then
              -- Empty `enum` is valid in Draft 2020-12 and denotes the empty language.
              extraConstraints := extraConstraints ++ [Schema.bot]
            else
              let mut prims : List Prim := []
              let mut allPrim := true
              let mut vals : List JVal := []
              for x in xs do
                vals := vals ++ [← parseJValP p x]
                match ← parsePrim? p x with
                | some pr => prims := prims ++ [pr]
                | none => allPrim := false
              if allPrim && primEnum.isNone then
                primEnum := some prims
              else if enumAny.isNone then
                enumAny := some vals
              else
                extraConstraints := extraConstraints ++ [Schema.mkAtom (enumAny := some vals)]
            hasAtomConstraint := true
          | _ => throw s!"{p}: expected an array"
        | "const" =>
          let jv ← parseJValP p v
          match ← parsePrim? p v with
          | some pr =>
            if primEnum.isNone then primEnum := some [pr]
            else extraConstraints := extraConstraints ++ [Schema.mkAtom { enum := some [pr] }]
          | none =>
            if enumAny.isNone then enumAny := some [jv]
            else extraConstraints := extraConstraints ++ [Schema.mkAtom (enumAny := some [jv])]
          hasAtomConstraint := true
        | "properties" =>
          match v with
          | .obj ps =>
            let mut out : List (String × Schema) := []
            for (pk, pv) in ps.toList do
              let s ← recParse s!"{p}/{escapeToken pk}" pv
              out := out ++ [(pk, s)]
            props := out
            hasAtomConstraint := true
          | _ => throw s!"{p}: expected an object"
        | "required" =>
          req ← parseStringArray p v
          hasAtomConstraint := true
        | "additionalProperties" =>
          add := some (← recParse p v)
          hasAtomConstraint := true
        | "minProperties" =>
          minP := some (← parseNat p v)
          hasAtomConstraint := true
        | "maxProperties" =>
          maxP := some (← parseNat p v)
          hasAtomConstraint := true
        | "propertyNames" =>
          pnames := some (← recParse p v)
          hasAtomConstraint := true
        | "dependentRequired" =>
          match v with
          | .obj ds =>
            let mut out : List (String × List String) := []
            for (dk, dv) in ds.toList do
              let rs ← parseStringArray s!"{p}/{escapeToken dk}" dv
              out := out ++ [(dk, rs)]
            depReq := out
            hasAtomConstraint := true
          | _ => throw s!"{p}: expected an object"
        | "dependentSchemas" =>
          match v with
          | .obj ds =>
            let mut out : List (String × Schema) := []
            for (dk, dv) in ds.toList do
              let s ← recParse s!"{p}/{escapeToken dk}" dv
              out := out ++ [(dk, s)]
            depSch := out
            hasAtomConstraint := true
          | _ => throw s!"{p}: expected an object"
        | "allOf" =>
          match v with
          | .arr xs =>
            if xs.isEmpty then throw s!"{p}: allOf must be non-empty"
            let mut subs : List Schema := []
            for idx in [:xs.size] do
              subs := subs ++ [← recParse s!"{p}/{idx}" xs[idx]!]
            extraConstraints := extraConstraints ++ [.allOf subs]
          | _ => throw s!"{p}: expected an array of schemas"
        | "anyOf" =>
          match v with
          | .arr xs =>
            if xs.isEmpty then throw s!"{p}: anyOf must be non-empty"
            let mut subs : List Schema := []
            for idx in [:xs.size] do
              subs := subs ++ [← recParse s!"{p}/{idx}" xs[idx]!]
            extraConstraints := extraConstraints ++ [.anyOf subs]
          | _ => throw s!"{p}: expected an array of schemas"
        | "oneOf" =>
          match v with
          | .arr xs =>
            if xs.isEmpty then throw s!"{p}: oneOf must be non-empty"
            let mut subs : List Schema := []
            for idx in [:xs.size] do
              subs := subs ++ [← recParse s!"{p}/{idx}" xs[idx]!]
            extraConstraints := extraConstraints ++ [.oneOf subs]
          | _ => throw s!"{p}: expected an array of schemas"
        | "not" =>
          let ns ← recParse p v
          extraConstraints := extraConstraints ++ [.not ns]
        | "if" =>
          ifS := some (← recParse p v)
        | "then" =>
          thenS := some (← recParse p v)
        | "else" =>
          elseS := some (← recParse p v)
        | "pattern" =>
          match v with
          | .str patStr =>
            match Regex.parseEcma? patStr with
            | some rx => extraConstraints := extraConstraints ++ [.pattern rx]
            | none => unsupported s!"{p} (regex outside verified subset)"
          | _ => throw s!"{p}: expected a string"
        | "patternProperties" =>
          match v with
          | .obj ps =>
            let mut out : List (Regex × Schema) := []
            for (pk, pv) in ps.toList do
              let sub ← recParse s!"{p}/{escapeToken pk}" pv
              match Regex.parseEcma? pk with
              | some rx => out := out ++ [(rx, sub)]
              | none => unsupported s!"{p}/{escapeToken pk} (regex outside verified subset)"
            patPropsList := out
          | _ => throw s!"{p}: expected an object"
        | "unevaluatedProperties" =>
          unevalPropsS := some (← recParse p v)
        | "unevaluatedItems" =>
          unevalItemsS := some (← recParse p v)
        | other =>
          if !annotationKeywords.contains other && !other.startsWith "x-" then
            unsupported p

      -- Build conditional if `if` is present (`then`/`else` without `if` are no-ops in 2020-12;
      -- `if` without `then`/`else` still evaluates and produces annotations for outer `unevaluated*`).
      match ifS with
      | some condIf =>
        extraConstraints := extraConstraints ++ [.cond condIf thenS elseS]
      | none => pure ()

      -- Build `contains` constraint (`minContains` defaults to 1; `minContains`/`maxContains`
      -- without `contains` are no-ops in 2020-12).
      let cont : Option (Schema × Nat × Option Nat) :=
        match containsSchema with
        | none => none
        | some cs => some (cs, minContains.getD 1, maxContains)

      let atomAdd : Option Schema :=
        if patPropsList.isEmpty then add else none
      if !patPropsList.isEmpty then
        extraConstraints := extraConstraints ++ [.patProps patPropsList (props.map Prod.fst) add]

      let atomSchema : Schema :=
        .atom
          { types, lower, upper, minLength, maxLength, minItems, maxItems, enum := primEnum }
          mult enumAny pref items uniq cont props req atomAdd minP maxP pnames depReq depSch

      let mut parts : List Schema := []
      if let some rs := refSchema then
        parts := parts ++ [rs]
      if hasAtomConstraint || (refSchema.isNone && extraConstraints.isEmpty) then
        parts := parts ++ [atomSchema]
      parts := parts ++ extraConstraints

      let core : Schema :=
        match parts with
        | [] => Schema.top
        | [single] => single
        | many => .allOf many
      let withUnevalProps : Schema :=
        match unevalPropsS with
        | some up => .unevalProps core up
        | none => core
      let withUnevalItems : Schema :=
        match unevalItemsS with
        | some ui => .unevalItems withUnevalProps ui
        | none => withUnevalProps
      pure withUnevalItems
    | _ => throw s!"{path}: schema must be a boolean or an object"

/-- Parse a JSON Schema 2020-12 document. Returns the schema together with any
unsupported keyword paths encountered. -/
def parseSchema (j : Json) : Except String (Schema × Array String) := do
  let resources := collectResources maxSchemaDepth "" "#" j
  let (s, st) ← (parseSchemaRec maxSchemaDepth resources j "" "#" [] "#" j).run {}
  pure (s, st.unsupported)

end SchemaFits.JsonFront
