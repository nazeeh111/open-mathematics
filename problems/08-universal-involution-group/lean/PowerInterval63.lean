import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows252 : List Cache.Line := powerLines% 252

theorem cert252 : Certified 252 :=
  Cache.sound Cache.verified 252 (by decide) rows252 (by decide +kernel)

private def rows253 : List Cache.Line := powerLines% 253

theorem cert253 : Certified 253 :=
  Cache.sound Cache.verified 253 (by decide) rows253 (by decide +kernel)

private def rows254 : List Cache.Line := powerLines% 254

theorem cert254 : Certified 254 :=
  Cache.sound Cache.verified 254 (by decide) rows254 (by decide +kernel)

private def rows255 : List Cache.Line := powerLines% 255

theorem cert255 : Certified 255 :=
  Cache.sound Cache.verified 255 (by decide) rows255 (by decide +kernel)

theorem range63 {j : Nat} (lo : 252 ≤ j) (hi : j < 256) : Certified j := by
  have cases : j = 252 ∨ j = 253 ∨ j = 254 ∨ j = 255 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert252
  · exact cert253
  · exact cert254
  · exact cert255

#print axioms range63

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
