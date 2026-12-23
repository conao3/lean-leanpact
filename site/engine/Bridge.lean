import Leanpact.Diff

open Lean

/-- Add a `…Text` twin next to every value the page prints, because JavaScript
    numbers cannot hold large integers or exact decimals. A counterexample is
    user data, so the traversal does not descend into it. -/
private partial def withText : Json → Json
  | .obj fields => Json.mkObj <| fields.toList.flatMap fun (key, value) =>
      if key == "counterexample" then [(key, value), (key ++ "Text", .str value.pretty)]
      else if key == "expected" || key == "actual" then
        [(key, value), (key ++ "Text", .str value.compress)]
      else [(key, withText value)]
  | value => value

/-- Compare `[old, new]`, a JSON array of two schema texts, in both directions. -/
@[export leanpact_web_diff]
def webDiff (request : String) : String :=
  match Json.parse request >>= fromJson? (α := List String) with
  | .ok [old, new] => (withText (Leanpact.Cli.runDiffWith [] old new).toJson).compress
  | _ => (Json.mkObj [("result", .str "error"),
      ("message", .str "expected two schema texts")]).compress

/-- Native reference for `check.mjs`: one result per argument, as a JSON array. -/
def main (requests : List String) : IO Unit :=
  IO.println (toJson (requests.map webDiff)).compress
