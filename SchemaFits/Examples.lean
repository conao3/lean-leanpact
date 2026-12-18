import SchemaFits.Compare

/-!
# Kernel-checked examples

These examples are evaluated by `rfl` (with all definitions unfoldable), so the Lean kernel itself runs
`check`. Together with `check_incompatible_sound` and
`check_compatible_sound` they give fully verified statements about concrete
schemas (stated in the model, not as JSON text).
-/

namespace SchemaFits.Examples

/-- `{"type": "integer", "minimum": n}` as a property schema. -/
def intAtLeast (n : Int) : Schema :=
  Schema.mkAtom { types := { Kinds.none with int := true }, lower := some ⟨n, false⟩ }

/-- `{"type": "object", "properties": {"age": intAtLeast n}, "required": ["age"]}`. -/
def ageSchema (n : Int) : Schema :=
  Schema.mkAtom
    (base := { types := { Kinds.none with obj := true } })
    (props := [("age", intAtLeast n)])
    (required := ["age"])

/-- Raising the minimum age from 17 to 18 breaks `{"age": 17}`. -/
theorem age_17_to_18 :
    check (ageSchema 17) (ageSchema 18) = .incompatible (.obj [("age", .num 17)]) := by
  with_unfolding_all rfl

/-- Hence `{"age": 17}` is accepted by the old schema and rejected by the new one. -/
theorem age_17_to_18_witness :
    Accepts (ageSchema 17) (.obj [("age", .num 17)]) ∧
    ¬ Accepts (ageSchema 18) (.obj [("age", .num 17)]) :=
  check_incompatible_sound age_17_to_18

/-- Lowering the minimum age from 18 to 17 is compatible. -/
theorem age_18_to_17 : check (ageSchema 18) (ageSchema 17) = .compatible := by
  with_unfolding_all rfl

/-- Hence every instance of the old schema is an instance of the new one. -/
theorem age_18_to_17_compatible : Compatible (ageSchema 18) (ageSchema 17) :=
  check_compatible_sound age_18_to_17

/-- Making an optional member required. -/
def nameEmail (req : List String) : Schema :=
  Schema.mkAtom
    (base := { types := { Kinds.none with obj := true } })
    (props := [("name", Schema.mkAtom { types := { Kinds.none with str := true } }),
               ("email", Schema.mkAtom { types := { Kinds.none with str := true } })])
    (required := req)

/-- A newly required member is reported with a minimal old instance. -/
theorem newly_required :
    check (nameEmail ["name"]) (nameEmail ["name", "email"]) =
      .incompatible (.obj [("name", .str "")]) := by
  with_unfolding_all rfl

/-- Dropping a requirement is compatible. -/
theorem dropped_requirement :
    check (nameEmail ["name", "email"]) (nameEmail ["name"]) = .compatible := by
  with_unfolding_all rfl

/-- Nested object schema widening (`user.age >= 18` -> `user.age >= 0`). -/
def nestedUser (n : Int) : Schema :=
  Schema.mkAtom
    (base := { types := { Kinds.none with obj := true } })
    (props := [("user", ageSchema n)])
    (required := ["user"])

theorem nested_user_widening :
    check (nestedUser 18) (nestedUser 0) = .compatible := by
  with_unfolding_all rfl

/-- Array schema widening (`items: integer >= 10` -> `items: integer >= 0`). -/
def intArrayAtLeast (n : Int) : Schema :=
  Schema.mkAtom
    (base := { types := { Kinds.none with arr := true } })
    (items := some (intAtLeast n))

theorem array_widening :
    check (intArrayAtLeast 10) (intArrayAtLeast 0) = .compatible := by
  with_unfolding_all rfl

/-- `multipleOf`: multiples of 6 are multiples of 3. -/
def multSchema (m : Rat) : Schema :=
  Schema.mkAtom
    (base := { types := { Kinds.none with int := true } })
    (multipleOf := some m)

theorem multipleOf_6_implies_3 :
    check (multSchema 6) (multSchema 3) = .compatible := by
  with_unfolding_all rfl

/-- Composition: `allOf [A, B]` is subsumed by `anyOf [B, C]`. -/
theorem allOf_to_anyOf :
    check (.allOf [intAtLeast 10, multSchema 2]) (.anyOf [multSchema 2, intAtLeast 100]) =
      .compatible := by
  with_unfolding_all rfl

/-- Compatibility shim: `FlatSchema` record syntax coerces directly to `Schema`. -/
def flatAge (n : Int) : FlatSchema :=
  { base := { types := { Kinds.none with obj := true } }
    props := [("age", { types := { Kinds.none with int := true }, lower := some ⟨Rat.ofInt n, false⟩ })]
    required := ["age"] }

theorem flat_shim_compatible :
    check (flatAge 18) (flatAge 17) = .compatible := by
  with_unfolding_all rfl

theorem age_widening :
    compareSchemas (intAtLeast 18) (intAtLeast 17) = .widened := by
  with_unfolding_all rfl

def labels := Schema.mkAtom { enum := some [.str "alphabet", .str "a", .str "z"] }

theorem minimum_label :
    check labels (.anyOf []) = .incompatible (.str "a") := by
  with_unfolding_all rfl

theorem tied_minimum_label :
    minimalWitnessB labels (.anyOf []) (.str "z") = true := by
  with_unfolding_all rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- At -5 both branches match, so exclusive choice rejects exactly that value. -/
theorem integer_overlap :
    check (Schema.mkAtom { types := { Kinds.none with int := true } })
      (.oneOf [Schema.mkAtom { upper := some ⟨-5, false⟩ }, intAtLeast (-5)]) =
      .incompatible (.num (-5)) := by
  with_unfolding_all rfl

end SchemaFits.Examples
