import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows244 : List Cache.Line := powerLines% 244

theorem cert244 : Certified 244 :=
  Cache.sound Cache.verified 244 (by decide) rows244 (by decide +kernel)

private def rows245 : List Cache.Line := powerLines% 245

theorem cert245 : Certified 245 :=
  Cache.sound Cache.verified 245 (by decide) rows245 (by decide +kernel)

private def rows246 : List Cache.Line := powerLines% 246

theorem cert246 : Certified 246 :=
  Cache.sound Cache.verified 246 (by decide) rows246 (by decide +kernel)

private def rows247 : List Cache.Line := powerLines% 247

theorem cert247 : Certified 247 :=
  Cache.sound Cache.verified 247 (by decide) rows247 (by decide +kernel)

theorem range61 {j : Nat} (lo : 244 ≤ j) (hi : j < 248) : Certified j := by
  have cases : j = 244 ∨ j = 245 ∨ j = 246 ∨ j = 247 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert244
  · exact cert245
  · exact cert246
  · exact cert247

#print axioms range61

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
