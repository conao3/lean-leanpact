import SchemaFits.ScalarSubsume

/-!
Exercise the real former completeness boundary. Every Unicode scalar value
appears once in the target. The second test removes exactly U+0000.
-/
open SchemaFits

def main : IO Unit := do
  let letters := (List.range 0x110000).filterMap fun i =>
    if i < 0xd800 || 0xdfff < i then some (Prim.str (String.singleton (Char.ofNat i))) else none
  let one : Scalar := {types := {Kinds.none with str := true}, minLength := some 1, maxLength := some 1}
  let target : Scalar := {enum := some letters}
  unless letters.length == 1112064 && scalarSub one target do
    throw (IO.userError "Full Unicode alphabet did not cover every one-character string")
  if scalarSub one {target with enum := some letters.tail} then
    throw (IO.userError "Missing U+0000 did not invalidate coverage")
  if scalarSub {one with maxLength := some (10^100)} {target with enum := some [.str "x"]} then
    throw (IO.userError "A single letter cannot cover every allowed length")
  IO.println "Unicode coverage verified for all 1,112,064 scalars, one missing symbol and an extreme length."
