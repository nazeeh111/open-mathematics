import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows196 : List Cache.Line := powerLines% 196

theorem cert196 : Certified 196 :=
  Cache.sound Cache.verified 196 (by decide) rows196 (by decide +kernel)

private def rows197 : List Cache.Line := powerLines% 197

theorem cert197 : Certified 197 :=
  Cache.sound Cache.verified 197 (by decide) rows197 (by decide +kernel)

private def rows198 : List Cache.Line := powerLines% 198

theorem cert198 : Certified 198 :=
  Cache.sound Cache.verified 198 (by decide) rows198 (by decide +kernel)

private def rows199 : List Cache.Line := powerLines% 199

theorem cert199 : Certified 199 :=
  Cache.sound Cache.verified 199 (by decide) rows199 (by decide +kernel)

theorem range49 {j : Nat} (lo : 196 ≤ j) (hi : j < 200) : Certified j := by
  have cases : j = 196 ∨ j = 197 ∨ j = 198 ∨ j = 199 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert196
  · exact cert197
  · exact cert198
  · exact cert199

private def rows200 : List Cache.Line := powerLines% 200

theorem cert200 : Certified 200 :=
  Cache.sound Cache.verified 200 (by decide) rows200 (by decide +kernel)

private def rows201 : List Cache.Line := powerLines% 201

theorem cert201 : Certified 201 :=
  Cache.sound Cache.verified 201 (by decide) rows201 (by decide +kernel)

private def rows202 : List Cache.Line := powerLines% 202

theorem cert202 : Certified 202 :=
  Cache.sound Cache.verified 202 (by decide) rows202 (by decide +kernel)

private def rows203 : List Cache.Line := powerLines% 203

theorem cert203 : Certified 203 :=
  Cache.sound Cache.verified 203 (by decide) rows203 (by decide +kernel)

theorem range50 {j : Nat} (lo : 200 ≤ j) (hi : j < 204) : Certified j := by
  have cases : j = 200 ∨ j = 201 ∨ j = 202 ∨ j = 203 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert200
  · exact cert201
  · exact cert202
  · exact cert203

private def rows204 : List Cache.Line := powerLines% 204

theorem cert204 : Certified 204 :=
  Cache.sound Cache.verified 204 (by decide) rows204 (by decide +kernel)

private def rows205 : List Cache.Line := powerLines% 205

theorem cert205 : Certified 205 :=
  Cache.sound Cache.verified 205 (by decide) rows205 (by decide +kernel)

private def rows206 : List Cache.Line := powerLines% 206

theorem cert206 : Certified 206 :=
  Cache.sound Cache.verified 206 (by decide) rows206 (by decide +kernel)

private def rows207 : List Cache.Line := powerLines% 207

theorem cert207 : Certified 207 :=
  Cache.sound Cache.verified 207 (by decide) rows207 (by decide +kernel)

theorem range51 {j : Nat} (lo : 204 ≤ j) (hi : j < 208) : Certified j := by
  have cases : j = 204 ∨ j = 205 ∨ j = 206 ∨ j = 207 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert204
  · exact cert205
  · exact cert206
  · exact cert207

private def rows208 : List Cache.Line := powerLines% 208

theorem cert208 : Certified 208 :=
  Cache.sound Cache.verified 208 (by decide) rows208 (by decide +kernel)

private def rows209 : List Cache.Line := powerLines% 209

theorem cert209 : Certified 209 :=
  Cache.sound Cache.verified 209 (by decide) rows209 (by decide +kernel)

private def rows210 : List Cache.Line := powerLines% 210

theorem cert210 : Certified 210 :=
  Cache.sound Cache.verified 210 (by decide) rows210 (by decide +kernel)

private def rows211 : List Cache.Line := powerLines% 211

theorem cert211 : Certified 211 :=
  Cache.sound Cache.verified 211 (by decide) rows211 (by decide +kernel)

theorem range52 {j : Nat} (lo : 208 ≤ j) (hi : j < 212) : Certified j := by
  have cases : j = 208 ∨ j = 209 ∨ j = 210 ∨ j = 211 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert208
  · exact cert209
  · exact cert210
  · exact cert211

theorem block49 {j : Nat} (lo : 196 ≤ j) (hi : j < 212) : Certified j := by
  by_cases h200 : j < 200
  · exact range49 lo h200
  by_cases h204 : j < 204
  · exact range50 (Nat.le_of_not_lt h200) h204
  by_cases h208 : j < 208
  · exact range51 (Nat.le_of_not_lt h204) h208
  exact range52 (Nat.le_of_not_lt h208) hi

#print axioms block49

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
