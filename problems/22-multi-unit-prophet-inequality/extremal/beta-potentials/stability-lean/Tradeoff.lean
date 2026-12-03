import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Prophet58.Stability

/-- Uniform upper bound on the gain when the long weight is u^k.
The factor u^(k+1) is the power s^(1+1/k) for s = u^k and k ≥ 1. -/
theorem tradeoff_upper (k : ℕ) (C K u step : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hu : 0 ≤ u) (hstep : 0 ≤ step)
    (hs : u ^ k ≤ 1 / 2) (hpow : 2 * C ≤ K ^ k) :
    C * u ^ k * step - (1 - u ^ k) * step ^ (k + 1) ≤ C * K * u ^ (k + 1) := by
  have huk : 0 ≤ u ^ k := pow_nonneg hu _
  have hpen : 0 ≤ (1 - u ^ k) * step ^ (k + 1) :=
    mul_nonneg (by linarith) (pow_nonneg hstep _)
  by_cases h : step ≤ K * u
  · calc
      _ ≤ C * u ^ k * step := sub_le_self _ hpen
      _ ≤ C * u ^ k * (K * u) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hC huk)
      _ = _ := by rw [pow_succ]; ring
  · have hx : (K * u) ^ k ≤ step ^ k :=
      pow_le_pow_left₀ (mul_nonneg hK hu) (le_of_not_ge h) k
    rw [mul_pow] at hx
    have hy := (mul_le_mul_of_nonneg_right hpow huk).trans hx
    have hz := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - u ^ k by linarith)
      (pow_nonneg hstep k)
    have hh : C * u ^ k ≤ (1 - u ^ k) * step ^ k := by linarith
    have hgain := mul_le_mul_of_nonneg_right hh hstep
    rw [pow_succ step k]
    calc
      _ ≤ 0 := by nlinarith only [hgain]
      _ ≤ _ := mul_nonneg (mul_nonneg hC hK) (pow_nonneg hu _)

/-- A trial step step = a u gives a lower bound of the same order, provided
the power a^k is sufficiently small. -/
theorem tradeoff_trial_lower (k : ℕ) (C a u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hpow : a ^ k ≤ C / 2) :
    (C * a / 2) * u ^ (k + 1) ≤
      C * u ^ k * (a * u) - (1 - u ^ k) * (a * u) ^ (k + 1) := by
  have huk : 0 ≤ u ^ k := pow_nonneg hu _
  have hscale := mul_le_mul_of_nonneg_right hpow (mul_nonneg ha (pow_nonneg hu (k + 1)))
  have hpen := mul_le_mul_of_nonneg_right (show 1 - u ^ k ≤ 1 by linarith)
    (pow_nonneg (mul_nonneg ha hu) (k + 1))
  rw [mul_pow, pow_succ a k, one_mul] at hpen
  rw [pow_succ u k] at hscale hpen ⊢
  rw [mul_pow, pow_succ a k, pow_succ u k]
  nlinarith only [hscale, hpen]

#print axioms tradeoff_upper
#print axioms tradeoff_trial_lower

end Prophet58.Stability
