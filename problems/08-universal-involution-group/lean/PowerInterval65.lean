import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows260 : List Cache.Line := powerLines% 260

theorem cert260 : Certified 260 :=
  Cache.sound Cache.verified 260 (by decide) rows260 (by decide +kernel)

private def rows261 : List Cache.Line := powerLines% 261

theorem cert261 : Certified 261 :=
  Cache.sound Cache.verified 261 (by decide) rows261 (by decide +kernel)

private def rows262 : List Cache.Line := powerLines% 262

theorem cert262 : Certified 262 :=
  Cache.sound Cache.verified 262 (by decide) rows262 (by decide +kernel)

private def rows263 : List Cache.Line := powerLines% 263

theorem cert263 : Certified 263 :=
  Cache.sound Cache.verified 263 (by decide) rows263 (by decide +kernel)

theorem range65 {j : Nat} (lo : 260 ≤ j) (hi : j < 264) : Certified j := by
  have cases : j = 260 ∨ j = 261 ∨ j = 262 ∨ j = 263 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert260
  · exact cert261
  · exact cert262
  · exact cert263

#print axioms range65

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
