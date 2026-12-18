import SchemaFits

-- Main theorems.
#print axioms SchemaFits.check_compatible_sound
#print axioms SchemaFits.check_incompatible_sound
#print axioms SchemaFits.check_incompatible_not_compatible
#print axioms SchemaFits.check_sound
-- Validator agreement.
#print axioms SchemaFits.validate_iff
#print axioms SchemaFits.scalarB_iff
#print axioms SchemaFits.enumB_iff
#print axioms SchemaFits.Prim.matches_iff
#print axioms SchemaFits.lowerB_iff
#print axioms SchemaFits.upperB_iff
#print axioms SchemaFits.lenB_iff
-- Subsumption.
#print axioms SchemaFits.subsumes_sound
#print axioms SchemaFits.objSub_prop
#print axioms SchemaFits.objSub_required
#print axioms SchemaFits.lookup_mem
#print axioms SchemaFits.scalarSub_sound
#print axioms SchemaFits.num_kind_allows
#print axioms SchemaFits.kindsSub_sound
#print axioms SchemaFits.lenSub_sound
#print axioms SchemaFits.upperSub_sound
#print axioms SchemaFits.lowerSub_sound
-- Kernel-evaluated examples.
#print axioms SchemaFits.Examples.age_17_to_18
#print axioms SchemaFits.Examples.age_17_to_18_witness
#print axioms SchemaFits.Examples.age_18_to_17
#print axioms SchemaFits.Examples.age_18_to_17_compatible
#print axioms SchemaFits.Examples.newly_required
#print axioms SchemaFits.Examples.dropped_requirement
