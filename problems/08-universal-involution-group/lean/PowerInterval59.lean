import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows236 : List Cache.Line := powerLines% 236

theorem cert236 : Certified 236 :=
  Cache.sound Cache.verified 236 (by decide) rows236 (by decide +kernel)

private def rows237 : List Cache.Line := powerLines% 237

theorem cert237 : Certified 237 :=
  Cache.sound Cache.verified 237 (by decide) rows237 (by decide +kernel)

private def rows238 : List Cache.Line := powerLines% 238

theorem cert238 : Certified 238 :=
  Cache.sound Cache.verified 238 (by decide) rows238 (by decide +kernel)

private def rows239 : List Cache.Line := powerLines% 239

theorem cert239 : Certified 239 :=
  Cache.sound Cache.verified 239 (by decide) rows239 (by decide +kernel)

theorem range59 {j : Nat} (lo : 236 ≤ j) (hi : j < 240) : Certified j := by
  have cases : j = 236 ∨ j = 237 ∨ j = 238 ∨ j = 239 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert236
  · exact cert237
  · exact cert238
  · exact cert239

#print axioms range59

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
