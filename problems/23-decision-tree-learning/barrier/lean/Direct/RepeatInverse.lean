import Direct.RepeatContracts

/-!
# Inverse means on the subset cube

Condition on one coordinate of the fair subset. The two conditional
averages of the reciprocals combine by the one-coordinate inequality.
Its two comparison constants are the exponential bounds given by the
induction hypotheses, so the resulting normalized average is at most one.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

variable (I : Type) [DecidableEq I]

namespace InverseProof

/-- Fixing the distinguished coordinate to either value preserves regularity. -/
theorem restrict (s : Finset I) (i : I) (hi : i ∉ s) (g : Finset I → ℝ)
    (hg : Regular (insert i s) g) :
    Regular s g ∧ Regular s (fun y => g (insert i y)) := by
  refine ⟨⟨fun y hy => hg.pos y (hy.trans (subset_insert i s)), ?_⟩,
    ⟨fun y hy => hg.pos _ (insert_subset_insert i hy), ?_⟩⟩
  · intro y hy j hj hjy
    exact hg.ratio y (hy.trans (subset_insert i s)) j (mem_insert_of_mem hj) hjy
  · intro y hy j hj hjy
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    have hj' : j ∉ insert i y := by simp [hji, hjy]
    simpa only [Finset.insert_comm j i y] using
      hg.ratio _ (insert_subset_insert i hy) j (mem_insert_of_mem hj) hj'

variable [Fintype I]

/-- The growth inequality survives averaging over the remaining coordinates. -/
theorem above_ratio (laws : Laws I) (s : Finset I) (i : I) (hi : i ∉ s)
    (g : Finset I → ℝ) (hg : Regular (insert i s) g) (x : Finset I) :
    above s x g ≤ 2 * above s x (fun y => g (insert i y)) := by
  unfold above
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y ⊆ s
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hg.ratio y (hy.trans (subset_insert i s)) i (mem_insert_self i s)
        (fun h => hi (hy h))) (laws.fill_nonneg s x y)
  · simp [fill, hy]

/-- If the old averages are a and b, the new averages are (a+b)/2 and b,
each with probability one half. -/
theorem invMean_insert (laws : Laws I) (s : Finset I) (i : I) (hi : i ∉ s)
    (g : Finset I → ℝ) :
    invMean (insert i s) g = ∑ x, fair s x *
      (1 / (above s x g + above s x (fun y => g (insert i y))) +
        1 / (2 * above s x (fun y => g (insert i y)))) := by
  unfold invMean
  rw [laws.fair_insert s i hi (fun x => (above (insert i s) x g)⁻¹),
    ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ⊆ s
  · rw [laws.fill_lo s x hx i hi, laws.fill_hi s x hx i hi, inv_div,
      one_div, one_div, mul_inv]
    ring
  · simp [fair, hx]

theorem normalized (s : Finset I) (u v : Finset I → ℝ) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hu : (∑ x, fair s x * u x) ≤ A) (hv : (∑ x, fair s x * v x) ≤ B) :
    (∑ x, fair s x * ((u x / A + 3 * (v x / B)) / 4)) ≤ 1 := by
  calc
    _ = ((∑ x, fair s x * u x) / A + 3 * ((∑ x, fair s x * v x) / B)) / 4 := by
      simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ 1 := by linarith only [(div_le_one hA).mpr hu, (div_le_one hB).mpr hv]

/-- Combine arbitrary positive upper bounds for the two restrictions. -/
theorem combine (laws : Laws I) (coin : CoinBound) (s : Finset I) (i : I) (hi : i ∉ s)
    (g : Finset I → ℝ) (hg : Regular (insert i s) g)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hu : invMean s g ≤ A) (hv : invMean s (fun y => g (insert i y)) ≤ B) :
    invMean (insert i s) g ≤ exp ((log A + 3 * log B) / 4) := by
  obtain ⟨h₀, h₁⟩ := restrict I s i hi g hg
  let u := fun x => (above s x g)⁻¹
  let v := fun x => (above s x (fun y => g (insert i y)))⁻¹
  let C := exp ((log A + 3 * log B) / 4)
  calc
    _ ≤ C * ∑ x, fair s x * ((u x / A + 3 * (v x / B)) / 4) := by
      rw [invMean_insert I laws s i hi, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm C]
      by_cases hx : x ⊆ s
      · exact mul_le_mul_of_nonneg_left
          (coin _ _ A B (laws.above_pos s x hx _ h₀.pos) (laws.above_pos s x hx _ h₁.pos)
            (above_ratio I laws s i hi g hg x) hA hB) (laws.fair_nonneg s x)
      · simp [fair, hx]
    _ ≤ C := mul_le_of_le_one_right (exp_pos _).le (normalized I s u v A B hA hB hu hv)

end InverseProof

variable [Fintype I]

theorem inverse_means (laws : Laws I) (coin : CoinBound) : InverseBound I := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have hp : 0 < g ∅ := hg.pos ∅ Subset.rfl
    simp [invMean, above, losses, fair, fill, keep, subset_empty, ite_mul, exp_neg, exp_log hp]
  | @insert i s hi ih =>
    intro g hg
    obtain ⟨h₀, h₁⟩ := InverseProof.restrict I s i hi g hg
    refine (InverseProof.combine I laws coin s i hi g hg _ _ (exp_pos _) (exp_pos _)
      (ih g h₀) (ih _ h₁)).trans_eq ?_
    rw [log_exp, log_exp]
    unfold losses
    rw [laws.keep_insert s i hi (fun y => log (g y))]
    congr 1
    ring

end Direct.Repetition.Lists
