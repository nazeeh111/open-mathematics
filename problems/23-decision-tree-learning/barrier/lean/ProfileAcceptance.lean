import Profile

/-! Audit the public endpoints of the supplementary formalization. -/
#print axioms Profile.Private.cubic
#print axioms Profile.Private.size
#print axioms Profile.Private.slots
#print axioms Profile.Private.fair
#print axioms Profile.lift_small
#print axioms Profile.lift_balanced
#print axioms Profile.conditional_error
#print axioms Profile.decode_two
#print axioms Profile.choose_two
#print axioms Profile.decode_size

example : 3 * 47 ≥ 2 * 64 := by decide
