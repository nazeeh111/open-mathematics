import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows240 : List Cache.Line := powerLines% 240

theorem cert240 : Certified 240 :=
  Cache.sound Cache.verified 240 (by decide) rows240 (by decide +kernel)

private def rows241 : List Cache.Line := powerLines% 241

theorem cert241 : Certified 241 :=
  Cache.sound Cache.verified 241 (by decide) rows241 (by decide +kernel)

private def rows242 : List Cache.Line := powerLines% 242

theorem cert242 : Certified 242 :=
  Cache.sound Cache.verified 242 (by decide) rows242 (by decide +kernel)

private def rows243 : List Cache.Line := powerLines% 243

theorem cert243 : Certified 243 :=
  Cache.sound Cache.verified 243 (by decide) rows243 (by decide +kernel)

theorem range60 {j : Nat} (lo : 240 ≤ j) (hi : j < 244) : Certified j := by
  have cases : j = 240 ∨ j = 241 ∨ j = 242 ∨ j = 243 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert240
  · exact cert241
  · exact cert242
  · exact cert243

#print axioms range60

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
