import SchemaFits.Check

/-!
# Kernel-checked examples

These examples are evaluated by `rfl` (with all definitions unfoldable), so the Lean kernel itself runs
`check`. Together with `check_incompatible_sound` and
`check_compatible_sound` they give fully verified statements about concrete
schemas (stated in the model, not as JSON text).
-/

namespace SchemaFits.Examples

/-- `{"type": "integer", "minimum": n}` as a property schema. -/
def intAtLeast (n : Int) : Scalar :=
  { types := { Kinds.none with int := true }, lower := some ⟨n, false⟩ }

/-- `{"type": "object", "properties": {"age": intAtLeast n}, "required": ["age"]}`. -/
def ageSchema (n : Int) : Schema :=
  { base := { types := { Kinds.none with obj := true } },
    props := [("age", intAtLeast n)],
    required := ["age"] }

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
  rfl

/-- Hence every instance of the old schema is an instance of the new one. -/
theorem age_18_to_17_compatible : Compatible (ageSchema 18) (ageSchema 17) :=
  check_compatible_sound age_18_to_17

/-- Making an optional member required. -/
def nameEmail (req : List String) : Schema :=
  { base := { types := { Kinds.none with obj := true } },
    props := [("name", { types := { Kinds.none with str := true } }),
              ("email", { types := { Kinds.none with str := true } })],
    required := req }

/-- A newly required member is reported with a minimal old instance. -/
theorem newly_required :
    check (nameEmail ["name"]) (nameEmail ["name", "email"]) =
      .incompatible (.obj [("name", .str "")]) := by
  with_unfolding_all rfl

/-- Dropping a requirement is compatible. -/
theorem dropped_requirement :
    check (nameEmail ["name", "email"]) (nameEmail ["name"]) = .compatible := by
  rfl

end SchemaFits.Examples
