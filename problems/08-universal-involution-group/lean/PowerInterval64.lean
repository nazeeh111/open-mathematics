import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows256 : List Cache.Line := powerLines% 256

theorem cert256 : Certified 256 :=
  Cache.sound Cache.verified 256 (by decide) rows256 (by decide +kernel)

private def rows257 : List Cache.Line := powerLines% 257

theorem cert257 : Certified 257 :=
  Cache.sound Cache.verified 257 (by decide) rows257 (by decide +kernel)

private def rows258 : List Cache.Line := powerLines% 258

theorem cert258 : Certified 258 :=
  Cache.sound Cache.verified 258 (by decide) rows258 (by decide +kernel)

private def rows259 : List Cache.Line := powerLines% 259

theorem cert259 : Certified 259 :=
  Cache.sound Cache.verified 259 (by decide) rows259 (by decide +kernel)

theorem range64 {j : Nat} (lo : 256 ≤ j) (hi : j < 260) : Certified j := by
  have cases : j = 256 ∨ j = 257 ∨ j = 258 ∨ j = 259 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert256
  · exact cert257
  · exact cert258
  · exact cert259

#print axioms range64

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
