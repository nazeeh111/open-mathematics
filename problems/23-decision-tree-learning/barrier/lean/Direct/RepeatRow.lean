import Direct.RepeatContracts

/-!
# The estimate for one row of the list calculation

The joint law writes the weighted code sum as an average over fair subsets.
Cauchy–Schwarz pairs each positive conditional mean with its reciprocal.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Lists

variable (I : Type) [DecidableEq I] [Fintype I]

namespace Row

theorem joint_sum (laws : Laws I) (s : Finset I) (p g : Finset I → ℝ) :
    (∑ y, keep s y * (code p y * g y)) = ∑ x, fair s x * (p x * above s x g) := by
  simp only [code, above, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_left_comm (p x) (fill s x y), ← mul_assoc (fair s x), laws.joint]
  simp only [mul_assoc]

/-- Any upper bound on the inverse mean gives the corresponding bound on
the squared average. We need positivity of `g` only on subsets of `s`. -/
theorem square_le (laws : Laws I) (s : Finset I) (p g : Finset I → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1) (hg : ∀ y, y ⊆ s → 0 < g y)
    (B : ℝ) (hB : invMean s g ≤ B) :
    avg s p ^ 2 ≤ (∑ y, keep s y * (code p y * g y)) * B := by
  rw [joint_sum I laws]
  have hA (x : Finset I) : 0 ≤ above s x g := by
    refine sum_nonneg fun y _ => ?_
    by_cases hy : y ⊆ s
    · exact mul_nonneg (laws.fill_nonneg s x y) (hg y hy).le
    · simp [fill, hy]
  have hi (x : Finset I) : 0 ≤ fair s x * (above s x g)⁻¹ :=
    mul_nonneg (laws.fair_nonneg s x) (inv_nonneg.mpr (hA x))
  calc
    _ ≤ (∑ x, fair s x * (p x ^ 2 * above s x g)) * invMean s g := by
      unfold avg invMean
      refine sum_sq_le_sum_mul_sum_of_sq_eq_mul univ ?_ (fun x _ => hi x) ?_
      · intro x _
        exact mul_nonneg (laws.fair_nonneg s x) (mul_nonneg (sq_nonneg _) (hA x))
      · intro x _
        by_cases hx : x ⊆ s
        · rw [mul_pow, sq (fair s x), mul_mul_mul_comm,
            mul_inv_cancel_right₀ (laws.above_pos s x hx g hg).ne']
        · simp [fair, hx]
    _ ≤ _ := by
      refine mul_le_mul (sum_le_sum ?_) hB (sum_nonneg fun x _ => hi x) (sum_nonneg ?_)
      · intro x _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sq_le (hp x) (hp' x)) (hA x))
          (laws.fair_nonneg s x)
      · intro x _
        exact mul_nonneg (laws.fair_nonneg s x) (mul_nonneg (hp x) (hA x))

end Row

/-- Combine the inverse mean bound with the tangent inequality for the
exponential. The input average is the only logarithm argument we cancel. -/
theorem row_estimate (laws : Laws I) (inv : InverseBound I) : RowBound I := by
  intro s p g hp hp' hg ha
  apply le_sub_iff_add_le.mpr
  refine (Real.add_one_le_exp _).trans ?_
  rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log ha, ← sq (avg s p)]
  apply (le_mul_inv_iff₀ (Real.exp_pos (losses s g))).mp
  rw [← Real.exp_neg]
  exact Row.square_le I laws s p g hp hp' hg.pos _ (inv s g hg)

end Direct.Repetition.Lists
