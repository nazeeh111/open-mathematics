import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Prophet58.ThinningVariation

theorem signed_steps (a : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, (a (i + 1) - a i)) = a m - a 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

/-- The sum of the positive parts of the steps is bounded by the sum of
their nonnegative upper caps. -/
theorem positive_variation (a e : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ i < m, a (i + 1) - a i ≤ e i) (he : ∀ i < m, 0 ≤ e i) :
    (∑ i ∈ range m, max 0 (a (i + 1) - a i)) ≤ ∑ i ∈ range m, e i := by
  apply sum_le_sum
  intro i hi
  exact max_le (he i (mem_range.mp hi)) (hstep i (mem_range.mp hi))

theorem variation_identity (a : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, |a (i + 1) - a i|) =
      a 0 - a m + 2 * ∑ i ∈ range m, max 0 (a (i + 1) - a i) := by
  have habs (x : ℝ) : |x| = 2 * max 0 x - x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_right hx]
      ring
    · have hle := le_of_not_ge hx
      rw [abs_of_nonpos hle, max_eq_left hle]
      ring
  calc
    _ = ∑ i ∈ range m, (2 * max 0 (a (i + 1) - a i) - (a (i + 1) - a i)) := by
      simp only [habs]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, signed_steps]
      ring

/-- Total absolute variation includes the signed decrease plus twice the
positive variation, so only upward steps require a cap. -/
theorem total_variation (a e : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ i < m, a (i + 1) - a i ≤ e i) (he : ∀ i < m, 0 ≤ e i) :
    (∑ i ∈ range m, |a (i + 1) - a i|) ≤ a 0 - a m + 2 * ∑ i ∈ range m, e i := by
  rw [variation_identity]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (positive_variation a e m hstep he) (by norm_num)) _

#print axioms signed_steps
#print axioms positive_variation
#print axioms variation_identity
#print axioms total_variation

end Prophet58.ThinningVariation
