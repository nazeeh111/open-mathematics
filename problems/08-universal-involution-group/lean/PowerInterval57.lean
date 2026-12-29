import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows228 : List Cache.Line := powerLines% 228

theorem cert228 : Certified 228 :=
  Cache.sound Cache.verified 228 (by decide) rows228 (by decide +kernel)

private def rows229 : List Cache.Line := powerLines% 229

theorem cert229 : Certified 229 :=
  Cache.sound Cache.verified 229 (by decide) rows229 (by decide +kernel)

private def rows230 : List Cache.Line := powerLines% 230

theorem cert230 : Certified 230 :=
  Cache.sound Cache.verified 230 (by decide) rows230 (by decide +kernel)

private def rows231 : List Cache.Line := powerLines% 231

theorem cert231 : Certified 231 :=
  Cache.sound Cache.verified 231 (by decide) rows231 (by decide +kernel)

theorem range57 {j : Nat} (lo : 228 ≤ j) (hi : j < 232) : Certified j := by
  have cases : j = 228 ∨ j = 229 ∨ j = 230 ∨ j = 231 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert228
  · exact cert229
  · exact cert230
  · exact cert231

#print axioms range57

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
