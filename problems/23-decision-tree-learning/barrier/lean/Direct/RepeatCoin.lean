import Direct.RepeatContracts

/-!
# The one-coordinate estimate for reciprocal means

Clearing denominators after raising the reciprocal mean to the fourth
power gives a polynomial with a double root at equal inputs. The factor
left over is nonnegative when the second input is at least half the first.
We then compare the normalized reciprocals by weighted AM–GM.
-/

open Real
namespace Direct.Repetition.Lists
namespace Coin

/-- The exponents encode the two retention weights, one quarter and three quarters. -/
theorem fourth_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2 * b) :
    a * b ^ 3 * (1 / (a + b) + 1 / (2 * b)) ^ 4 ≤ 1 := by
  have h : a * (a + 3 * b) ^ 4 ≤ 16 * b * (a + b) ^ 4 := by
    rw [← sub_nonneg]
    calc
      0 ≤ (a - b) ^ 2 * (16 * b ^ 3 + 15 * a * b ^ 2 + a ^ 2 * (2 * b - a)) := by
        have hd := sub_nonneg.mpr hab
        positivity
      _ = 16 * b * (a + b) ^ 4 - a * (a + 3 * b) ^ 4 := by ring
  have hf : 1 / (a + b) + 1 / (2 * b) = (a + 3 * b) / ((a + b) * (2 * b)) := by
    rw [div_add_div 1 1 (add_pos ha hb).ne' (by positivity)]
    ring
  rw [hf, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  calc
    a * b ^ 3 * (a + 3 * b) ^ 4 = a * (a + 3 * b) ^ 4 * b ^ 3 := by ring
    _ ≤ 16 * b * (a + b) ^ 4 * b ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((a + b) * (2 * b)) ^ 4 := by ring

/-- Apply the tangent inequality for the log after dividing each input by the mean. -/
theorem log_mean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log x + 3 * log y) / 4 ≤ log ((x + 3 * y) / 4) := by
  let m := (x + 3 * y) / 4
  have hm : 0 < m := by unfold m; positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hx hm)
  have h₂ := log_le_sub_one_of_pos (div_pos hy hm)
  rw [log_div hx.ne' hm.ne'] at h₁
  rw [log_div hy.ne' hm.ne'] at h₂
  have he : x / m + 3 * (y / m) = 4 := by
    rw [← mul_div_assoc, ← add_div, div_eq_iff hm.ne']
    unfold m
    ring
  change (log x + 3 * log y) / 4 ≤ log m
  linarith only [h₁, h₂, he]

end Coin

/-- Normalize the two reciprocals by arbitrary positive comparison means A and B. -/
theorem coin_estimate : CoinBound := by
  intro a b A B ha hb hab hA hB
  have hf : 0 < 1 / (a + b) + 1 / (2 * b) := by positivity
  have hm : 0 < (a⁻¹ / A + 3 * (b⁻¹ / B)) / 4 := by positivity
  have hp := log_le_log (mul_pos (mul_pos ha (pow_pos hb 3)) (pow_pos hf 4))
    (Coin.fourth_power ha hb hab)
  rw [log_mul (by positivity) (by positivity), log_mul ha.ne' (by positivity),
    log_pow, log_pow, log_one] at hp
  simp only [Nat.cast_ofNat] at hp
  have hg := Coin.log_mean (div_pos (inv_pos.mpr ha) hA) (div_pos (inv_pos.mpr hb) hB)
  rw [log_div (inv_ne_zero ha.ne') hA.ne', log_div (inv_ne_zero hb.ne') hB.ne',
    log_inv, log_inv] at hg
  apply (log_le_log_iff hf (mul_pos (exp_pos _) hm)).mp
  rw [log_mul (exp_pos _).ne' hm.ne', log_exp]
  linarith only [hp, hg]

end Direct.Repetition.Lists
