import PowerVerifiedSheets
import PowerCoefficient224
import PowerCache225

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512


theorem cert225 : Certified 225 :=
  Cache.sound Cache.verified 225 (by decide) Cache.eq225 Cache.table225

private def rows226 : List Cache.Line := powerLines% 226

theorem cert226 : Certified 226 :=
  Cache.sound Cache.verified 226 (by decide) rows226 (by decide +kernel)

private def rows227 : List Cache.Line := powerLines% 227

theorem cert227 : Certified 227 :=
  Cache.sound Cache.verified 227 (by decide) rows227 (by decide +kernel)

theorem range56 {j : Nat} (lo : 224 ≤ j) (hi : j < 228) : Certified j := by
  have cases : j = 224 ∨ j = 225 ∨ j = 226 ∨ j = 227 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert224
  · exact cert225
  · exact cert226
  · exact cert227

#print axioms range56

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
