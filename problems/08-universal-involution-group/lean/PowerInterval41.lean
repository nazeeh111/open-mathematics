import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows164 : List Cache.Line := powerLines% 164

theorem cert164 : Certified 164 :=
  Cache.sound Cache.verified 164 (by decide) rows164 (by decide +kernel)

private def rows165 : List Cache.Line := powerLines% 165

theorem cert165 : Certified 165 :=
  Cache.sound Cache.verified 165 (by decide) rows165 (by decide +kernel)

private def rows166 : List Cache.Line := powerLines% 166

theorem cert166 : Certified 166 :=
  Cache.sound Cache.verified 166 (by decide) rows166 (by decide +kernel)

private def rows167 : List Cache.Line := powerLines% 167

theorem cert167 : Certified 167 :=
  Cache.sound Cache.verified 167 (by decide) rows167 (by decide +kernel)

theorem range41 {j : Nat} (lo : 164 ≤ j) (hi : j < 168) : Certified j := by
  have cases : j = 164 ∨ j = 165 ∨ j = 166 ∨ j = 167 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert164
  · exact cert165
  · exact cert166
  · exact cert167

private def rows168 : List Cache.Line := powerLines% 168

theorem cert168 : Certified 168 :=
  Cache.sound Cache.verified 168 (by decide) rows168 (by decide +kernel)

private def rows169 : List Cache.Line := powerLines% 169

theorem cert169 : Certified 169 :=
  Cache.sound Cache.verified 169 (by decide) rows169 (by decide +kernel)

private def rows170 : List Cache.Line := powerLines% 170

theorem cert170 : Certified 170 :=
  Cache.sound Cache.verified 170 (by decide) rows170 (by decide +kernel)

private def rows171 : List Cache.Line := powerLines% 171

theorem cert171 : Certified 171 :=
  Cache.sound Cache.verified 171 (by decide) rows171 (by decide +kernel)

theorem range42 {j : Nat} (lo : 168 ≤ j) (hi : j < 172) : Certified j := by
  have cases : j = 168 ∨ j = 169 ∨ j = 170 ∨ j = 171 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert168
  · exact cert169
  · exact cert170
  · exact cert171

private def rows172 : List Cache.Line := powerLines% 172

theorem cert172 : Certified 172 :=
  Cache.sound Cache.verified 172 (by decide) rows172 (by decide +kernel)

private def rows173 : List Cache.Line := powerLines% 173

theorem cert173 : Certified 173 :=
  Cache.sound Cache.verified 173 (by decide) rows173 (by decide +kernel)

private def rows174 : List Cache.Line := powerLines% 174

theorem cert174 : Certified 174 :=
  Cache.sound Cache.verified 174 (by decide) rows174 (by decide +kernel)

private def rows175 : List Cache.Line := powerLines% 175

theorem cert175 : Certified 175 :=
  Cache.sound Cache.verified 175 (by decide) rows175 (by decide +kernel)

theorem range43 {j : Nat} (lo : 172 ≤ j) (hi : j < 176) : Certified j := by
  have cases : j = 172 ∨ j = 173 ∨ j = 174 ∨ j = 175 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert172
  · exact cert173
  · exact cert174
  · exact cert175

private def rows176 : List Cache.Line := powerLines% 176

theorem cert176 : Certified 176 :=
  Cache.sound Cache.verified 176 (by decide) rows176 (by decide +kernel)

private def rows177 : List Cache.Line := powerLines% 177

theorem cert177 : Certified 177 :=
  Cache.sound Cache.verified 177 (by decide) rows177 (by decide +kernel)

private def rows178 : List Cache.Line := powerLines% 178

theorem cert178 : Certified 178 :=
  Cache.sound Cache.verified 178 (by decide) rows178 (by decide +kernel)

private def rows179 : List Cache.Line := powerLines% 179

theorem cert179 : Certified 179 :=
  Cache.sound Cache.verified 179 (by decide) rows179 (by decide +kernel)

theorem range44 {j : Nat} (lo : 176 ≤ j) (hi : j < 180) : Certified j := by
  have cases : j = 176 ∨ j = 177 ∨ j = 178 ∨ j = 179 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert176
  · exact cert177
  · exact cert178
  · exact cert179

theorem block41 {j : Nat} (lo : 164 ≤ j) (hi : j < 180) : Certified j := by
  by_cases h168 : j < 168
  · exact range41 lo h168
  by_cases h172 : j < 172
  · exact range42 (Nat.le_of_not_lt h168) h172
  by_cases h176 : j < 176
  · exact range43 (Nat.le_of_not_lt h172) h176
  exact range44 (Nat.le_of_not_lt h176) hi

#print axioms block41

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
