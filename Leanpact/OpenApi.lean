import Leanpact.Cli
import Leanpact.Yaml

/-! A conservative, offline OpenAPI 3.0 and 3.1 contract projection. This front end
checks JSON values at API boundaries, not HTTP clients, routing or deployments. -/
open Lean
namespace Leanpact

inductive ApiDirection where | request | response deriving BEq, Repr

/-- The actual inclusion checked at each HTTP boundary. -/
def apiDirectedCheck (d : ApiDirection) (old new : Schema) : Verdict :=
  match d with
  | .request => check old new
  | .response => check new old

/-- Requests accepted before a compatible change must remain accepted. -/
theorem apiRequestCompatible {old new : Schema}
    (h : apiDirectedCheck .request old new = .compatible) :
    Compatible old new := check_compatible_sound h

/-- Responses produced after a compatible change must satisfy the old contract. -/
theorem apiResponseCompatible {old new : Schema}
    (h : apiDirectedCheck .response old new = .compatible) :
    Compatible new old := check_compatible_sound h

/-- A breaking request is old client input rejected by the new contract. -/
theorem apiRequestWitness {old new : Schema} {w : JVal}
    (h : apiDirectedCheck .request old new = .incompatible w) :
    Accepts old w ∧ ¬ Accepts new w := check_incompatible_sound h

/-- A breaking response is new server output rejected by the old contract. -/
theorem apiResponseWitness {old new : Schema} {w : JVal}
    (h : apiDirectedCheck .response old new = .incompatible w) :
    Accepts new w ∧ ¬ Accepts old w := check_incompatible_sound h

/-- OpenAPI response dispatch for a particular HTTP status, in precedence order. -/
def apiResponseSelector (selectors : List String) (code : Nat) : Option String :=
  let exact := toString code
  let family := toString (code / 100) ++ "XX"
  if selectors.contains exact then some exact
  else if selectors.contains family then some family
  else if selectors.contains "default" then some "default" else none

/-- Select the first declared key in exact, class, default order, regardless
of the order of the response definitions in the API document. -/
theorem apiResponseSelector_priority (selectors : List String) (code : Nat) :
    apiResponseSelector selectors code =
      [toString code, toString (code / 100) ++ "XX", "default"].find? selectors.contains := by
  simp [apiResponseSelector, List.find?_cons]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Compare each effective combination of declared response contracts once.
The first coordinate belongs to the new server. An absent second coordinate
means that the old client contract has no response for that status. -/
def apiResponseCases (old new : List String) : List (String × Option String) :=
  ((List.range' 100 500).filterMap fun c =>
    (apiResponseSelector new c).map (fun key => (key, apiResponseSelector old c))).eraseDups

/-- Deduplication loses no covered status and invents no extra contract pair. -/
theorem apiResponseCases_iff (old new : List String) (key : String) (prior : Option String) :
    (key, prior) ∈ apiResponseCases old new ↔
      ∃ c, 100 ≤ c ∧ c ≤ 599 ∧ apiResponseSelector new c = some key ∧
        apiResponseSelector old c = prior := by
  rw [apiResponseCases, List.mem_eraseDups, List.mem_filterMap]
  have range (c : Nat) : c ∈ List.range' 100 500 ↔ 100 ≤ c ∧ c ≤ 599 := by
    rw [List.mem_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro h
      exact ⟨c - 100, by omega, by omega⟩
  simp only [range, Option.map_eq_some_iff, Prod.mk.injEq, and_assoc]
  constructor
  · rintro ⟨c, lo, hi, k, hs, rfl, hp⟩
    exact ⟨c, lo, hi, hs, hp⟩
  · rintro ⟨c, lo, hi, hs, hp⟩
    exact ⟨c, lo, hi, key, hs, rfl, hp⟩

namespace OpenApi
open Cli

private abbrev M := Except Outcome
private def bad {α} (s : String) : M α := .error {status := .error, message := s}
private def unknown {α} (s : String) : M α := .error {status := .unknown, message := s}
private def pairs (p : String) : Json → M (List (String × Json))
  | .obj m => pure m.toList
  | _ => bad s!"{p}: expected an object"
private def at? (j : Json) (k : String) := (j.getObjVal? k).toOption
private def get (j : Json) (k p : String) : M Json :=
  match at? j k with | some v => pure v | none => bad s!"{p}: missing {k}"
private def str (j : Json) (p : String) : M String :=
  match j with | .str v => pure v | _ => bad s!"{p}: expected a string"
private def reqString (j : Json) (k p : String) := do str (← get j k p) (p ++ "/" ++ k)
private def optionalBool (j : Json) (k p : String) : M Bool :=
  match at? j k with
  | none => pure false
  | some (.bool b) => pure b
  | _ => bad s!"{p}/{k}: expected a boolean"
/-- Specification extensions carry vendor metadata and never affect a contract. -/
private def isExtension (k : String) : Bool := k.startsWith "x-"
private def only (p : String) (j : Json) (keys : List String) : M Unit := do
  for (k,_) in ← pairs p j do
    if !isExtension k && !keys.contains k then unknown s!"{p}/{k}: unsupported OpenAPI field"
private def emptyObj := Json.mkObj []

private def parseDoc (p s : String) : M Json := do
  if s.utf8ByteSize > 2097152 then unknown s!"{p}: exceeds 2 MiB input limit"
  let t := s.trimAscii.toString
  let isFlowYaml :=
    t.startsWith "{" &&
    let after := (t.drop 1).trimAscii.toString
    !after.isEmpty && !after.startsWith "}" && !after.startsWith "\""
  if (t.startsWith "{" || t.startsWith "[") && !isFlowYaml then
    match Yaml.checkJsonKeys s with
    | .error (.depthLimit e) => unknown s!"{p}: {e}"
    | .error (.invalid e) => bad s!"{p}: {e}"
    | .ok () => pure ()
    if let some sanitized := JsonFront.sanitizeExtremeExponents s then
      match Json.parse sanitized with
      | .ok _ => unknown s!"{p}: number exponent exceeds limit"
      | .error e => bad s!"{p}: invalid JSON: {e}"
    else
      match Json.parse s with | .ok j => pure j | .error e => bad s!"{p}: invalid JSON: {e}"
  else
    match Yaml.parse s with | .ok j => pure j | .error e => unknown s!"{p}: {e}"

private def target (doc : Json) (kind ref p : String) : M Json := do
  let pre := "#/components/" ++ kind ++ "/"
  if !ref.startsWith pre then unknown s!"{p}: only local {pre} references are supported ({ref})"
  let k := (ref.drop pre.length).toString
  if k.isEmpty || !(k.toList.all (fun c => c.isAlphanum || "-_.".toList.contains c)) then
    unknown s!"{p}: unsupported component name or pointer {ref}"
  let c ← get doc "components" p
  let entries ← get c kind p
  get entries k ref

private def is30 (doc : Json) : Bool :=
  ((at? doc "openapi").bind (·.getStr?.toOption)).any (·.startsWith "3.0.")

private def objectRef (doc j : Json) (kind p : String) : M Json := do
  if let some ref := at? j "$ref" then
    if !(is30 doc) then only p j ["$ref","summary","description"]
    let dest ← target doc kind (← str ref p) p
    if (at? dest "$ref").isSome then unknown s!"{p}: chained {kind} reference"
    return dest
  return j

private def eachSchemaKey (k : String) := ["properties","patternProperties","dependentSchemas","$defs","definitions"].contains k
private def arraySchemaKey (k : String) := ["allOf","anyOf","oneOf","prefixItems"].contains k
private def oneSchemaKey (k : String) := ["not","if","then","else","additionalProperties","unevaluatedProperties",
  "propertyNames","items","contains","unevaluatedItems","contentSchema"].contains k

/-- Translate one OpenAPI 3.0 Schema Object, with each child translated
separately by `expand`. In this dialect a Reference Object replaces its
siblings. Nullable modifies only an explicit local type and does not bypass
constraints such as enum, allOf or not. -/
private def normalize30 (j : Json) (p : String) : M Json := do
  let .obj m := j | bad s!"{p}: expected an OpenAPI 3.0 Schema Object or Reference Object"
  if let some ref := at? j "$ref" then return Json.mkObj [("$ref", ref)]
  only p j ["title","multipleOf","maximum","exclusiveMaximum","minimum","exclusiveMinimum",
    "maxLength","minLength","pattern","maxItems","minItems","uniqueItems","maxProperties",
    "minProperties","required","enum","type","allOf","oneOf","anyOf","not","items",
    "properties","additionalProperties","description","format","default","nullable",
    "example","externalDocs","deprecated"]
  let nullable ← optionalBool j "nullable" p
  let lower ← optionalBool j "exclusiveMinimum" p
  let upper ← optionalBool j "exclusiveMaximum" p
  if (at? j "exclusiveMinimum").isSome && (at? j "minimum").isNone then
    bad s!"{p}: exclusiveMinimum requires minimum in OpenAPI 3.0"
  if (at? j "exclusiveMaximum").isSome && (at? j "maximum").isNone then
    bad s!"{p}: exclusiveMaximum requires maximum in OpenAPI 3.0"
  let mut out := []
  for (k,v) in m.toList do
    if ["nullable","exclusiveMinimum","exclusiveMaximum","example","externalDocs"].contains k then continue
    if k == "type" then
      let t ← str v (p ++ "/type")
      if !["string","integer","number","object","array","boolean"].contains t then
        bad s!"{p}: invalid OpenAPI 3.0 type {t}"
      if t == "array" && (at? j "items").isNone then bad s!"{p}: array requires items in OpenAPI 3.0"
      out := (k, if nullable then Json.arr #[v, .str "null"] else v) :: out
    else if k == "minimum" && lower then out := ("exclusiveMinimum", v) :: out
    else if k == "maximum" && upper then out := ("exclusiveMaximum", v) :: out
    else out := (k,v) :: out
  return Json.mkObj out

/-- Expand reachable local component references. In 3.1 schema siblings apply conjunctively.
Cycles, scope-changing keywords and direction-sensitive annotations fail closed. -/
private def expand (doc j : Json) (p : String) (seen : List String) (fuel : Nat) :
    StateT Nat M Json :=
  match fuel with
  | 0 => liftM (unknown s!"{p}: schema expansion limit reached")
  | fuel' + 1 => do
    let n ← MonadState.get
    if n >= 12000 then liftM (unknown s!"{p}: schema expansion limit reached")
    MonadState.set (n+1)
    let j ← if is30 doc then liftM (normalize30 j p) else pure j
    match j with
    | .obj m =>
      let mut out := []
      for (k,v) in m.toList do
        if ["$id","$dynamicRef","$anchor","$dynamicAnchor","readOnly","writeOnly","discriminator",
            "xml","nullable","$vocabulary"].contains k then
          liftM (unknown s!"{p}/{k}: unsupported direction-dependent keyword, dialect, or reference scope")
        if ["$ref","example","externalDocs"].contains k || isExtension k then continue
        let mut val := v
        if eachSchemaKey k then
          if let .obj fields := v then
            let mut ps := []
            for (name,s) in fields.toList do
              ps := (name, ← expand doc s (p ++ "/" ++ k ++ "/" ++ name) seen fuel') :: ps
            val := Json.mkObj ps
        else if arraySchemaKey k then
          if let .arr arr := v then
            let mut xs := #[]
            for s in arr do xs := xs.push (← expand doc s (p ++ "/" ++ k) seen fuel')
            val := .arr xs
        else if oneSchemaKey k && !(k == "additionalProperties" && v.getBool?.isOk) then
          val ← expand doc v (p ++ "/" ++ k) seen fuel'
        out := (k,val) :: out
      if let some r := at? j "$ref" then
        let ref ← liftM (str r p)
        if seen.contains ref then liftM (unknown s!"{p}: recursive schema reference {ref}")
        let dest ← liftM (target doc "schemas" ref p)
        let sub ← expand doc dest ref (ref::seen) fuel'
        if out.isEmpty then return sub
        -- A sibling unevaluated* must see annotations from the referenced schema.
        -- Rewriting it as a separate allOf branch would lose those annotations.
        if (at? j "unevaluatedProperties").isSome || (at? j "unevaluatedItems").isSome then
          liftM (unknown s!"{p}: unevaluated sibling of component reference")
        return Json.mkObj [("allOf",Json.arr #[sub,Json.mkObj out])]
      return Json.mkObj out
    | _ => return j

private def schema (doc j : Json) (p : String) : M Schema := do
  let (expanded,_) ← (expand doc j p [] 96).run 0
  match JsonFront.parseSchema expanded with
  | .error e => bad s!"{p}: {e}"
  | .ok (s,us) =>
    if !us.isEmpty then unknown (p ++ ": unsupported schema: " ++ String.intercalate "; " us.toList)
    else return s

private structure Param where
  key : String
  required : Bool
  s : Schema
  style : String
  explode : Bool

private structure Op where
  name : String
  params : List Param
  requiredBody : Bool
  body : Option (List (String × Schema))
  responses : List (String × List (String × Schema))

private def content (doc j : Json) (p : String) : M (List (String × Schema)) := do
  let mut result := []
  for (media,entry) in ← pairs p j do
    if !(media == media.toLower && media.startsWith "application/" &&
        (media == "application/json" || media.endsWith "+json")) || media.contains '*' || media.contains ';' then
      unknown s!"{p}/{media}: only explicit JSON media types are supported"
    only (p++"/"++media) entry ["schema","example","examples"]
    let s ← schema doc ((at? entry "schema").getD emptyObj) (p ++ "/" ++ media ++ "/schema")
    result := (media,s) :: result
  return result

private def params (doc j : Json) (p : String) : M (List Param) := do
  let .arr xs := j | bad s!"{p}: parameters must be an array"
  let mut ps := []
  for x in xs do
    let x ← objectRef doc x "parameters" p
    only p x ["in","name","schema","required","description","deprecated","style","explode","example","examples"]
    let loc ← reqString x "in" p
    let name ← reqString x "name" p
    if !["query","header","cookie","path"].contains loc then bad s!"{p}: invalid parameter location {loc}"
    if loc == "header" && ["accept","content-type","authorization"].contains name.toLower then
      unknown s!"{p}: reserved header parameter {name}"
    let key := loc ++ ":" ++ (if loc == "header" then name.toLower else name)
    if ps.any (fun (v : Param) => v.key == key) then bad s!"{p}: duplicate parameter {key}"
    let required ← optionalBool x "required" p
    if loc == "path" && !required then bad s!"{p}: path parameter {name} must be required"
    let sty := if loc == "header" || loc == "path" then "simple" else "form"
    let style ← str ((at? x "style").getD (.str sty)) p
    if style != sty then unknown s!"{p}: unsupported serialization style {style}"
    let explode ← if (at? x "explode").isSome then optionalBool x "explode" p else pure (style == "form")
    let s ← schema doc (← get x "schema" p) (p ++ "/" ++ key ++ "/schema")
    ps := ⟨key,required,s,style,explode⟩ :: ps
  return ps

private def methods := ["get","put","post","delete","options","head","patch","trace"]

private def project (doc : Json) (p : String) : M (List Op) := do
  let v ← reqString doc "openapi" p
  if !((v.startsWith "3.1." || v.startsWith "3.0.") && (v.drop 4).toString.toNat?.isSome) then
    unknown s!"{p}: unsupported OpenAPI version {v}; expected 3.0.x or 3.1.x"
  only p doc ["openapi","info","paths","components","tags","externalDocs","jsonSchemaDialect"]
  if let some dial := at? doc "jsonSchemaDialect" then
    if is30 doc then unknown s!"{p}: jsonSchemaDialect is unsupported in OpenAPI 3.0"
    if !(["https://spec.openapis.org/oas/3.1/dialect/base","https://json-schema.org/draft/2020-12/schema"].contains (← str dial p)) then
      unknown s!"{p}: unsupported jsonSchemaDialect"
  let info ← get doc "info" p
  let _ ← reqString info "title" p
  let _ ← reqString info "version" p
  if let some cs := at? doc "components" then
    let supported := ["schemas","parameters","requestBodies","responses"]
    only (p++"/components") cs (if is30 doc then supported else "pathItems" :: supported)
  let paths ← pairs (p++"/paths") (← get doc "paths" p)
  let mut ops := []
  for (path,rawItem) in paths do
    if isExtension path then continue
    if !path.startsWith "/" then unknown s!"{p}/paths/{path}: unsupported path key"
    if is30 doc && (at? rawItem "$ref").isSome then unknown s!"{p}{path}: unsupported 3.0 Path Item reference"
    let pathItem ← objectRef doc rawItem "pathItems" (p++path)
    only (p++path) pathItem (["summary","description","parameters"] ++ methods)
    let base ← params doc ((at? pathItem "parameters").getD (.arr #[])) (p ++ path ++ "/parameters")
    for method in methods do
      let some op := at? pathItem method | continue
      let name := method.toUpper ++ " " ++ path
      only name op ["summary","description","operationId","tags","deprecated","externalDocs","parameters","requestBody","responses"]
      let overrides ← params doc ((at? op "parameters").getD (.arr #[])) (name ++ "/parameters")
      let ps := overrides ++ base.filter (fun v => !overrides.any (fun x => x.key == v.key))
      let mut body := none
      let mut req := false
      if let some b := at? op "requestBody" then
        let b ← objectRef doc b "requestBodies" name
        only name b ["description","required","content"]
        req ← optionalBool b "required" name
        body := some (← content doc (← get b "content" name) (name ++ "/requestBody/content"))
      let mut rs := []
      for (code,entry) in ← pairs name (← get op "responses" name) do
        if isExtension code then continue
        let specific := code.length == 3 && code.toList.all Char.isDigit &&
          code.toNat?.any (fun k => k >= 100 && k <= 599)
        if !specific && !["1XX","2XX","3XX","4XX","5XX","default"].contains code then
          unknown s!"{name}/responses/{code}: unsupported response selector"
        let e ← objectRef doc entry "responses" name
        only name e ["description","content"]
        let _ ← reqString e "description" name
        let media ← content doc ((at? e "content").getD emptyObj) (name ++ "/responses/" ++ code ++ "/content")
        rs := (code,media) :: rs
      if rs.isEmpty then bad s!"{name}: responses cannot be empty"
      ops := ⟨name,ps,req,body,rs⟩ :: ops
  return ops.reverse

structure Finding where
  operation : String
  location : String
  direction : String
  result : Outcome
  /-- One concrete HTTP status exercising the selected response definitions. -/
  response : Option (Nat × String × Option String) := none

private def mkFinding (op loc dir : String) (s : Status) (msg : String) : Finding :=
  ⟨op,loc,dir,{status := s, message := msg},none⟩

private def diff (op loc : String) (d : ApiDirection) (a b : Schema) : Finding := Id.run do
  let dir := if d == .request then "request" else "response"
  let kind := if d == .request then "old request allowed, new request rejected" else "new response allowed, old response rejected"
  match apiDirectedCheck d a b with
  | .compatible => return mkFinding op loc dir .compatible "schema inclusion proved"
  | .unknown => return mkFinding op loc dir .unknown "schema inclusion not established"
  | .incompatible w =>
    if let some j := JsonFront.ofJVal w then
      if let .ok w' := Json.parse j.compress >>= JsonFront.toJVal Cli.maxDepth then
        let (src,dst) := if d == .request then (a,b) else (b,a)
        if IsWitness src dst w' then
          let minimum := if minimalWitnessB src dst w' then some w'.witnessCost else none
          let outcome : Outcome :=
            { status := .incompatible, counterexample := some j, message := kind, minimumCost := minimum }
          return ⟨op, loc, dir, outcome, none⟩
    return mkFinding op loc dir .unknown "counterexample failed JSON round-trip"

private def compare (a b : List Op) : Array Finding := Id.run do
  let mut fs := #[]
  for old in a do
    let n := old.name
    let some new := b.find? (fun op => op.name == n) | fs := fs.push (mkFinding n "operation" "request" .incompatible "operation removed"); continue
    for np in new.params do
      let loc := "parameters/" ++ np.key
      if let some op := old.params.find? (fun q => q.key == np.key) then
        if op.style != np.style || op.explode != np.explode then
          fs := fs.push (mkFinding n loc "request" .unknown "parameter serialization changed")
          continue
        if np.required && !op.required then fs := fs.push (mkFinding n loc "request" .incompatible "an optional parameter is now required")
        fs := fs.push (diff n loc .request op.s np.s)
      else if np.required then fs := fs.push (mkFinding n loc "request" .incompatible "new required parameter")
      else fs := fs.push (mkFinding n loc "request" .unknown "new optional parameter: previously unspecified values may now be constrained")
    for op in old.params do
      if !new.params.any (fun q => q.key == op.key) then
        fs := fs.push (mkFinding n ("parameters/" ++ op.key) "request" .unknown "old parameter is no longer documented")
    if new.requiredBody && !old.requiredBody then fs := fs.push (mkFinding n "requestBody" "request" .incompatible "request body is now required")
    if old.body.isSome && new.body.isNone then fs := fs.push (mkFinding n "requestBody" "request" .incompatible "request body removed")
    for (m,s) in old.body.getD [] do
      let loc := "requestBody/content/" ++ m
      if let some t := (new.body.getD []).lookup m then fs := fs.push (diff n loc .request s t)
      else fs := fs.push (mkFinding n loc "request" .incompatible "previous request media type removed")
    let before := old.responses.map Prod.fst
    let after := new.responses.map Prod.fst
    for (key, prior) in apiResponseCases before after do
      let loc := "responses/" ++ key
      let some res := new.responses.lookup key |
        fs := fs.push (mkFinding n loc "response" .unknown "response selector could not be resolved")
        continue
      -- Use one concrete status as a reproducer, even when a range or default
      -- declaration matched. Skip the scan for explicit status selectors.
      let status := key.toNat? <|> (prior.bind String.toNat?) <|> (List.range' 100 500).find?
        (fun c => apiResponseSelector after c == some key && apiResponseSelector before c == prior)
      let decorate := fun (f : Finding) => {f with response := status.map fun c => (c, key, prior)}
      if let some prev := prior.bind (fun k => old.responses.lookup k) then
        if res.isEmpty != prev.isEmpty then fs := fs.push (decorate (mkFinding n loc "response" .incompatible "response body presence changed"))
        for (m,t) in res do
          if let some s := prev.lookup m then fs := fs.push (decorate (diff n (loc++"/content/"++m) .response s t))
          else fs := fs.push (decorate (mkFinding n (loc++"/content/"++m) "response" .incompatible "new response media type outside old contract"))
      else fs := fs.push (decorate (mkFinding n loc "response" .incompatible "new response status outside old contract"))
  return fs

structure Report where
  status : Status
  message : String
  oldCount : Nat := 0
  newCount : Nat := 0
  findings : Array Finding := #[]

private def evaluate (a b : String) : M Report := do
  let old ← project (← parseDoc "old" a) "old"
  let new ← project (← parseDoc "new" b) "new"
  let fs := compare old new
  let findings := fs.filter (fun f => f.result.status != .compatible)
  let status := if findings.any (fun f => f.result.status == .incompatible) then Status.incompatible
    else if !findings.isEmpty then Status.unknown else Status.compatible
  return ⟨status, "OpenAPI JSON contract comparison", old.length, new.length, findings⟩

/-- Report a failure that prevented the comparison, with no operations or findings. -/
def Report.ofOutcome (o : Outcome) : Report := {status := o.status, message := o.message}

def run (a b : String) : Report :=
  match evaluate a b with
  | .ok r => r
  | .error e => .ofOutcome e

def Report.toJson (r : Report) : Json := Json.mkObj [
  ("result",.str r.status.name), ("message",.str r.message),
  ("operationCounts",Json.mkObj [("old",Lean.toJson r.oldCount),("new",Lean.toJson r.newCount)]),
  ("findings",.arr (r.findings.map fun f => Json.mkObj
    ([("operation",.str f.operation),("location",.str f.location),("direction",.str f.direction)] ++
    (match f.response with
     | some (code, key, prior) =>
       [("statusCode", Lean.toJson code), ("newSelector", .str key), ("oldSelector", Lean.toJson prior)]
     | none => []) ++
    (f.result.toJson.getObj?.toOption.map (·.toList)).getD [])))]

def Report.toText (r : Report) : String :=
  String.intercalate "\n" ([s!"{r.status.name}: {r.message} ({r.oldCount} old operations, {r.newCount} new)"] ++
    r.findings.toList.map (fun f =>
      let detail := match f.response with
        | some (code, key, prior) =>
          s!" HTTP {code} (old {prior.getD "undeclared"}, new {key})"
        | none => ""
      s!"{f.operation} {f.location} [{f.direction}]{detail}: {f.result.toText}"))

end OpenApi
end Leanpact
