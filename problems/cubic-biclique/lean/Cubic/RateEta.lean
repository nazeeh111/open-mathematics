import Cubic.RateHellinger
import Cubic.Eta

/-! A linear deficit in the fourth moment for the triangle factor (3.5). -/
noncomputable section
namespace Cubic.Rate
open Finset

private lemma coefficient : Spec.wheelCoefficient ≤ 21 / 4 := by
  have hl : 88 / 51 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh : 22 / (3 * Real.sqrt 3) ≤ 17 / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hl])
  unfold Spec.wheelCoefficient
  linarith only [hh]

private lemma max_deficit {k s r : ℝ} (hk : 1 ≤ k) (hs : 0 ≤ s) (hl : s ≤ 1)
    (hr : 0 ≤ r) (h₀ : (1 + 3 * s) ^ 2 ≤ k) (h₁ : 1 + 16 / 3 * s ≤ k ^ (8/9 : ℝ))
    (h₂ : r ≤ 1 + 21 / 4 * s) :
    s / 304 ≤ 1 - max (k ^ (-1/6 : ℝ)) (r ^ (1/4 : ℝ) / k ^ (2/9 : ℝ)) := by
  have hp := zero_lt_one.trans_le hk
  have hc : 0 ≤ 1 - s / 76 := by linarith only [hl]
  have hss : s ^ 2 ≤ s := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hl)]
  have hbase : 1 + 3 * s ≤ k ^ (2/3 : ℝ) := by
    calc
      _ ≤ Real.sqrt k := (Real.le_sqrt (by positivity) hp.le).mpr h₀
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have ha : (k ^ (-1 / 6 : ℝ)) ^ 4 ≤ 1 - s / 76 := by
    rw [← Real.rpow_mul_natCast hp.le,
      show (-1/6 : ℝ) * ↑(4 : ℕ) = -(2/3) by norm_num,
      Real.rpow_neg hp.le,← one_div,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    linarith only [hs,hss,mul_le_mul_of_nonneg_left hbase hc]
  have hb : (r ^ (1 / 4 : ℝ) / k ^ (2 / 9 : ℝ)) ^ 4 ≤ 1 - s / 76 := by
    rw [div_pow,← Real.rpow_mul_natCast hr,← Real.rpow_mul_natCast hp.le,
      show (1/4 : ℝ) * ↑(4 : ℕ) = 1 by norm_num,Real.rpow_one,
      show (2/9 : ℝ) * ↑(4 : ℕ) = 8/9 by norm_num,
      div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    linarith only [hss,h₂,mul_le_mul_of_nonneg_left h₁ hc]
  let t := max (k ^ (-1/6 : ℝ)) (r ^ (1/4 : ℝ) / k ^ (2/9 : ℝ))
  have ht : t ^ 4 ≤ 1 - s / 76 := by
    unfold t
    rcases max_choice (k ^ (-1/6 : ℝ)) (r ^ (1/4 : ℝ) / k ^ (2/9 : ℝ)) with h | h
    · rwa [h]
    · rwa [h]
  have hn := mul_nonneg (sq_nonneg (t - 1)) (add_nonneg (sq_nonneg (t + 1)) (by norm_num : (0:ℝ) ≤ 2))
  change s / 304 ≤ 1 - t
  linarith only [hn,ht]

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

theorem triangle (h : Normal W μ) :
    fourth W μ / 304 ≤ 1 - paperEta W μ := by
  classical
  have hk := one_le_K h
  obtain ⟨hs,hl⟩ := fourth_range h
  apply max_deficit hk hs hl (envelope_pos h).le (K_lower h)
  · apply (show Odd (9 : ℕ) from ⟨4,rfl⟩).pow_le_pow.mp
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hk),
      show (8/9 : ℝ) * ↑(9 : ℕ) = (↑(8 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    exact wheel_pow_of_upper h le_rfl
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right coefficient hs)

end Cubic.Rate
