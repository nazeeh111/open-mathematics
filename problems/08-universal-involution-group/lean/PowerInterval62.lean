import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows248 : List Cache.Line := powerLines% 248

theorem cert248 : Certified 248 :=
  Cache.sound Cache.verified 248 (by decide) rows248 (by decide +kernel)

private def rows249 : List Cache.Line := powerLines% 249

theorem cert249 : Certified 249 :=
  Cache.sound Cache.verified 249 (by decide) rows249 (by decide +kernel)

private def rows250 : List Cache.Line := powerLines% 250

theorem cert250 : Certified 250 :=
  Cache.sound Cache.verified 250 (by decide) rows250 (by decide +kernel)

private def rows251 : List Cache.Line := powerLines% 251

theorem cert251 : Certified 251 :=
  Cache.sound Cache.verified 251 (by decide) rows251 (by decide +kernel)

theorem range62 {j : Nat} (lo : 248 ≤ j) (hi : j < 252) : Certified j := by
  have cases : j = 248 ∨ j = 249 ∨ j = 250 ∨ j = 251 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert248
  · exact cert249
  · exact cert250
  · exact cert251

#print axioms range62

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
