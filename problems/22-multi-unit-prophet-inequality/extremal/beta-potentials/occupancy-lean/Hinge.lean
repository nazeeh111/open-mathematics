import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Prophet58.BetaPotentials

/-- The maximum gap between a hinge and its endpoint chord is bounded by
the endpoint-spread error at the mean. Here w is the right endpoint weight. -/
theorem hinge_chord_error (lo hi w t : ℝ)
    (hlo : lo ≤ hi) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    let mean := (1 - w) * lo + w * hi
    min mean t - ((1 - w) * min lo t + w * min hi t) ≤
      w * (1 - w) * (hi - lo) := by
  dsimp
  have hwl : 0 ≤ 1 - w := sub_nonneg.mpr hw₁
  have hm₀ : lo ≤ (1 - w) * lo + w * hi := by
    nlinarith only [mul_nonneg hw₀ (sub_nonneg.mpr hlo)]
  have hm₁ : (1 - w) * lo + w * hi ≤ hi := by
    nlinarith only [mul_nonneg hwl (sub_nonneg.mpr hlo)]
  have hpos : 0 ≤ w * (1 - w) * (hi - lo) :=
    mul_nonneg (mul_nonneg hw₀ hwl) (sub_nonneg.mpr hlo)
  by_cases ht₀ : t ≤ lo
  · rw [min_eq_right (ht₀.trans hm₀), min_eq_right ht₀, min_eq_right (ht₀.trans hlo)]
    nlinarith only [hpos]
  by_cases ht₁ : hi ≤ t
  · rw [min_eq_left (hm₁.trans ht₁), min_eq_left (hlo.trans ht₁), min_eq_left ht₁]
    simpa using hpos
  rw [min_eq_left (le_of_not_ge ht₀), min_eq_right (le_of_not_ge ht₁)]
  by_cases ht : t ≤ (1 - w) * lo + w * hi
  · rw [min_eq_right ht]
    nlinarith only [mul_nonneg hwl (sub_nonneg.mpr ht)]
  · have ht' := le_of_not_ge ht
    rw [min_eq_left ht']
    nlinarith only [mul_nonneg hw₀ (sub_nonneg.mpr ht')]

#print axioms hinge_chord_error

end Prophet58.BetaPotentials
