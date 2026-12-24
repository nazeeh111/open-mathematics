import Cubic.LowerBasic

/-! The wheel estimate after clearing the denominator in its exponent. -/
noncomputable section
namespace Cubic
open Finset

/-- Bernoulli's inequality at exponent 16/9, with both sides raised to 9.
The difference polynomial has nonnegative coefficients and no linear term. -/
private lemma bernoulli16 {s : ℝ} (hs : 0 ≤ s) :
    (1 + (16 / 3 : ℝ) * s) ^ 9 ≤ (1 + 3 * s) ^ 16 := by
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem wheel_pow_of_upper {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}
    (h : Normal W μ)
    {r : ℝ} (hu : r ≤ 1 + (16 / 3 : ℝ) *
      (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2)) :
    r ^ 9 ≤ K W μ ^ 8 := by
  let s := ∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2
  have hs : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (h.mass i)
    (sum_nonneg fun j _ => mul_nonneg (h.mass j) (sq_nonneg _))
  calc
    _ ≤ (1 + (16 / 3 : ℝ) * s) ^ 9 := (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow_le_pow.mpr hu
    _ ≤ (1 + 3 * s) ^ 16 := bernoulli16 hs
    _ = ((1 + 3 * s) ^ 2) ^ 8 := pow_mul _ 2 8
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (K_lower h) 8

end Cubic
