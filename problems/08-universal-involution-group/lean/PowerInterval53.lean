import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows212 : List Cache.Line := powerLines% 212

theorem cert212 : Certified 212 :=
  Cache.sound Cache.verified 212 (by decide) rows212 (by decide +kernel)

private def rows213 : List Cache.Line := powerLines% 213

theorem cert213 : Certified 213 :=
  Cache.sound Cache.verified 213 (by decide) rows213 (by decide +kernel)

private def rows214 : List Cache.Line := powerLines% 214

theorem cert214 : Certified 214 :=
  Cache.sound Cache.verified 214 (by decide) rows214 (by decide +kernel)

private def rows215 : List Cache.Line := powerLines% 215

theorem cert215 : Certified 215 :=
  Cache.sound Cache.verified 215 (by decide) rows215 (by decide +kernel)

theorem range53 {j : Nat} (lo : 212 ≤ j) (hi : j < 216) : Certified j := by
  have cases : j = 212 ∨ j = 213 ∨ j = 214 ∨ j = 215 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert212
  · exact cert213
  · exact cert214
  · exact cert215

private def rows216 : List Cache.Line := powerLines% 216

theorem cert216 : Certified 216 :=
  Cache.sound Cache.verified 216 (by decide) rows216 (by decide +kernel)

private def rows217 : List Cache.Line := powerLines% 217

theorem cert217 : Certified 217 :=
  Cache.sound Cache.verified 217 (by decide) rows217 (by decide +kernel)

private def rows218 : List Cache.Line := powerLines% 218

theorem cert218 : Certified 218 :=
  Cache.sound Cache.verified 218 (by decide) rows218 (by decide +kernel)

private def rows219 : List Cache.Line := powerLines% 219

theorem cert219 : Certified 219 :=
  Cache.sound Cache.verified 219 (by decide) rows219 (by decide +kernel)

theorem range54 {j : Nat} (lo : 216 ≤ j) (hi : j < 220) : Certified j := by
  have cases : j = 216 ∨ j = 217 ∨ j = 218 ∨ j = 219 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert216
  · exact cert217
  · exact cert218
  · exact cert219

private def rows220 : List Cache.Line := powerLines% 220

theorem cert220 : Certified 220 :=
  Cache.sound Cache.verified 220 (by decide) rows220 (by decide +kernel)

private def rows221 : List Cache.Line := powerLines% 221

theorem cert221 : Certified 221 :=
  Cache.sound Cache.verified 221 (by decide) rows221 (by decide +kernel)

private def rows222 : List Cache.Line := powerLines% 222

theorem cert222 : Certified 222 :=
  Cache.sound Cache.verified 222 (by decide) rows222 (by decide +kernel)

private def rows223 : List Cache.Line := powerLines% 223

theorem cert223 : Certified 223 :=
  Cache.sound Cache.verified 223 (by decide) rows223 (by decide +kernel)

theorem range55 {j : Nat} (lo : 220 ≤ j) (hi : j < 224) : Certified j := by
  have cases : j = 220 ∨ j = 221 ∨ j = 222 ∨ j = 223 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert220
  · exact cert221
  · exact cert222
  · exact cert223

theorem block53 {j : Nat} (lo : 212 ≤ j) (hi : j < 224) : Certified j := by
  by_cases h216 : j < 216
  · exact range53 lo h216
  by_cases h220 : j < 220
  · exact range54 (Nat.le_of_not_lt h216) h220
  exact range55 (Nat.le_of_not_lt h220) hi

#print axioms block53

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
