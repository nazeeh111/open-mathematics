import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows232 : List Cache.Line := powerLines% 232

theorem cert232 : Certified 232 :=
  Cache.sound Cache.verified 232 (by decide) rows232 (by decide +kernel)

private def rows233 : List Cache.Line := powerLines% 233

theorem cert233 : Certified 233 :=
  Cache.sound Cache.verified 233 (by decide) rows233 (by decide +kernel)

private def rows234 : List Cache.Line := powerLines% 234

theorem cert234 : Certified 234 :=
  Cache.sound Cache.verified 234 (by decide) rows234 (by decide +kernel)

private def rows235 : List Cache.Line := powerLines% 235

theorem cert235 : Certified 235 :=
  Cache.sound Cache.verified 235 (by decide) rows235 (by decide +kernel)

theorem range58 {j : Nat} (lo : 232 ≤ j) (hi : j < 236) : Certified j := by
  have cases : j = 232 ∨ j = 233 ∨ j = 234 ∨ j = 235 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert232
  · exact cert233
  · exact cert234
  · exact cert235

#print axioms range58

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
