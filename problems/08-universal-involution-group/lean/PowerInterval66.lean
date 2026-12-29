import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows264 : List Cache.Line := powerLines% 264

theorem cert264 : Certified 264 :=
  Cache.sound Cache.verified 264 (by decide) rows264 (by decide +kernel)

private def rows265 : List Cache.Line := powerLines% 265

theorem cert265 : Certified 265 :=
  Cache.sound Cache.verified 265 (by decide) rows265 (by decide +kernel)

private def rows266 : List Cache.Line := powerLines% 266

theorem cert266 : Certified 266 :=
  Cache.sound Cache.verified 266 (by decide) rows266 (by decide +kernel)

private def rows267 : List Cache.Line := powerLines% 267

theorem cert267 : Certified 267 :=
  Cache.sound Cache.verified 267 (by decide) rows267 (by decide +kernel)

theorem range66 {j : Nat} (lo : 264 ≤ j) (hi : j < 268) : Certified j := by
  have cases : j = 264 ∨ j = 265 ∨ j = 266 ∨ j = 267 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert264
  · exact cert265
  · exact cert266
  · exact cert267

#print axioms range66

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
