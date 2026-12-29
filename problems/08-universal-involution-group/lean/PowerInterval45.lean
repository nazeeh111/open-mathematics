import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows180 : List Cache.Line := powerLines% 180

theorem cert180 : Certified 180 :=
  Cache.sound Cache.verified 180 (by decide) rows180 (by decide +kernel)

private def rows181 : List Cache.Line := powerLines% 181

theorem cert181 : Certified 181 :=
  Cache.sound Cache.verified 181 (by decide) rows181 (by decide +kernel)

private def rows182 : List Cache.Line := powerLines% 182

theorem cert182 : Certified 182 :=
  Cache.sound Cache.verified 182 (by decide) rows182 (by decide +kernel)

private def rows183 : List Cache.Line := powerLines% 183

theorem cert183 : Certified 183 :=
  Cache.sound Cache.verified 183 (by decide) rows183 (by decide +kernel)

theorem range45 {j : Nat} (lo : 180 ≤ j) (hi : j < 184) : Certified j := by
  have cases : j = 180 ∨ j = 181 ∨ j = 182 ∨ j = 183 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert180
  · exact cert181
  · exact cert182
  · exact cert183

private def rows184 : List Cache.Line := powerLines% 184

theorem cert184 : Certified 184 :=
  Cache.sound Cache.verified 184 (by decide) rows184 (by decide +kernel)

private def rows185 : List Cache.Line := powerLines% 185

theorem cert185 : Certified 185 :=
  Cache.sound Cache.verified 185 (by decide) rows185 (by decide +kernel)

private def rows186 : List Cache.Line := powerLines% 186

theorem cert186 : Certified 186 :=
  Cache.sound Cache.verified 186 (by decide) rows186 (by decide +kernel)

private def rows187 : List Cache.Line := powerLines% 187

theorem cert187 : Certified 187 :=
  Cache.sound Cache.verified 187 (by decide) rows187 (by decide +kernel)

theorem range46 {j : Nat} (lo : 184 ≤ j) (hi : j < 188) : Certified j := by
  have cases : j = 184 ∨ j = 185 ∨ j = 186 ∨ j = 187 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert184
  · exact cert185
  · exact cert186
  · exact cert187

private def rows188 : List Cache.Line := powerLines% 188

theorem cert188 : Certified 188 :=
  Cache.sound Cache.verified 188 (by decide) rows188 (by decide +kernel)

private def rows189 : List Cache.Line := powerLines% 189

theorem cert189 : Certified 189 :=
  Cache.sound Cache.verified 189 (by decide) rows189 (by decide +kernel)

private def rows190 : List Cache.Line := powerLines% 190

theorem cert190 : Certified 190 :=
  Cache.sound Cache.verified 190 (by decide) rows190 (by decide +kernel)

private def rows191 : List Cache.Line := powerLines% 191

theorem cert191 : Certified 191 :=
  Cache.sound Cache.verified 191 (by decide) rows191 (by decide +kernel)

theorem range47 {j : Nat} (lo : 188 ≤ j) (hi : j < 192) : Certified j := by
  have cases : j = 188 ∨ j = 189 ∨ j = 190 ∨ j = 191 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert188
  · exact cert189
  · exact cert190
  · exact cert191

private def rows192 : List Cache.Line := powerLines% 192

theorem cert192 : Certified 192 :=
  Cache.sound Cache.verified 192 (by decide) rows192 (by decide +kernel)

private def rows193 : List Cache.Line := powerLines% 193

theorem cert193 : Certified 193 :=
  Cache.sound Cache.verified 193 (by decide) rows193 (by decide +kernel)

private def rows194 : List Cache.Line := powerLines% 194

theorem cert194 : Certified 194 :=
  Cache.sound Cache.verified 194 (by decide) rows194 (by decide +kernel)

private def rows195 : List Cache.Line := powerLines% 195

theorem cert195 : Certified 195 :=
  Cache.sound Cache.verified 195 (by decide) rows195 (by decide +kernel)

theorem range48 {j : Nat} (lo : 192 ≤ j) (hi : j < 196) : Certified j := by
  have cases : j = 192 ∨ j = 193 ∨ j = 194 ∨ j = 195 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert192
  · exact cert193
  · exact cert194
  · exact cert195

theorem block45 {j : Nat} (lo : 180 ≤ j) (hi : j < 196) : Certified j := by
  by_cases h184 : j < 184
  · exact range45 lo h184
  by_cases h188 : j < 188
  · exact range46 (Nat.le_of_not_lt h184) h188
  by_cases h192 : j < 192
  · exact range47 (Nat.le_of_not_lt h188) h192
  exact range48 (Nat.le_of_not_lt h192) hi

#print axioms block45

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
