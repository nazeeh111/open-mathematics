import Cubic.LowerPower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Comparison of the wheel and K₃,₃ partition functions. -/

noncomputable section
namespace Cubic
open Finset

/-- Translate the ninth-power estimate into the wheel exponent used by the edge costs. -/
theorem wheel_of_upper {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ)
    (hu : (∑ x, μ x * wheel W μ x) ≤ 1 + (16 / 3 : ℝ) *
      (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2)) :
    (∑ x, μ x * wheel W μ x) ≤ K W μ ^ (8 / 9 : ℝ) := by
  have hk : 0 ≤ K W μ := zero_le_one.trans (one_le_K h)
  apply (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow_le_pow.mp
  rw [← Real.rpow_mul_natCast hk,
    show (8 / 9 : ℝ) * ↑(9 : ℕ) = (↑(8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact wheel_pow_of_upper h hu

end Cubic
