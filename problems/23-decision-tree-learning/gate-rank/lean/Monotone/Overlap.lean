import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local majority obstruction can hold simultaneously for many
different slots. Charge one error on a word at most once, using a
denominator which can be determined before revealing that slot. -/
namespace CubeTree.Overlap
open Finset

/-- The slot counts c i are nonnegative. Even on a word where they all
vanish, the lemma holds without positivity of the W i in this degenerate case. -/
theorem once {I : Type} (s : Finset I) (c W : I → ℚ)
    (good : ∀ i ∈ s, 0 ≤ c i)
    (dominates : ∀ i ∈ s, (∑ j ∈ s, c j) ≤ W i) :
    (∑ i ∈ s, c i / W i) ≤ 1 := by
  let z := ∑ j ∈ s, c j
  by_cases hp : 0 < z
  · calc
      _ ≤ ∑ i ∈ s, c i / z := sum_le_sum
        (fun i hi => div_le_div_of_nonneg_left (good i hi) hp (dominates i hi))
      _ = 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul]
        exact mul_inv_cancel₀ hp.ne'
  have zero : ∀ i ∈ s, c i = 0 := by
    intro i hi
    exact le_antisymm ((single_le_sum good hi).trans (le_of_not_gt hp)) (good i hi)
  rw [sum_eq_zero (fun i hi => by rw [zero i hi,zero_div])]
  exact zero_le_one

/-- Cauchy--Schwarz for a finite joint measure on words and slots.
a i may include both the probability and the pivotal indicator. -/
theorem inverse {I : Type} (s : Finset I) (a W : I → ℚ)
    (good : ∀ i ∈ s, 0 ≤ a i)
    (pos : ∀ i ∈ s, 0 < W i)
    (live : 0 < ∑ i ∈ s, a i * W i) :
    (∑ i ∈ s, a i)^2 ≤ (∑ i ∈ s, a i / W i) * ∑ i ∈ s, a i * W i := by
  let m := ∑ i ∈ s, a i
  let d := ∑ i ∈ s, a i * W i
  have one : ∀ i ∈ s, (2*d*m) * a i ≤
      d^2 * (a i / W i) + m^2 * (a i * W i) := by
    intro i hi
    apply le_of_mul_le_mul_right _ (pos i hi)
    have cancel : a i / W i * W i = a i := div_mul_cancel₀ _ (pos i hi).ne'
    rw [add_mul, mul_assoc (d^2), cancel]
    nlinarith only [mul_nonneg (good i hi) (sq_nonneg (d-m*W i))]
  have h := sum_le_sum one
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ live
  change d * m^2 ≤ d * ((∑ i ∈ s, a i / W i) * d)
  change 2*d*m*m ≤ d^2 * _ + m^2*d at h
  nlinarith only [h]

/-- Apply after conditioning only on other slots' information. -/
theorem error {I : Type} (s : Finset I) (a W : I → ℚ) (p err : ℚ)
    (good : ∀ i ∈ s, 0 ≤ a i)
    (pos : ∀ i ∈ s, 0 < W i)
    (live : 0 < ∑ i ∈ s, a i * W i)
    (nonneg : 0 ≤ p)
    (localBound : p * (∑ i ∈ s, a i / W i) ≤ err) :
    p * (∑ i ∈ s, a i)^2 ≤ err * ∑ i ∈ s, a i * W i := by
  have first := mul_le_mul_of_nonneg_left (inverse s a W good pos live) nonneg
  rw [← mul_assoc] at first
  exact first.trans (mul_le_mul_of_nonneg_right localBound live.le)

end CubeTree.Overlap
