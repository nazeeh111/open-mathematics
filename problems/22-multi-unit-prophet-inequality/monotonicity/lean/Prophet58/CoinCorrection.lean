import Prophet58.CoinFactorial
import Prophet58.CoinPeak

/-! Extract an additive variance saving that works down to one fair pair. -/
namespace Prophet58.Coin
noncomputable section
open Bulk Real

def coeff : ℝ := 399/1000
def saving : ℝ := 533/5000

theorem exp_gain {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2) :
    1 ≤ (1-saving*t)*exp (3/50*t+3/50*t) := by
  have b := sum_le_exp_of_nonneg (show 0 ≤ 3/50*t+3/50*t by positivity) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have w : 0 ≤ 1-saving*t := by unfold saving; linarith only [hu]
  apply le_trans _ (mul_le_mul_of_nonneg_left b w)
  unfold saving
  have s := sub_nonneg.mpr hu
  linarith only [ht,mul_nonneg ht s,mul_nonneg (sq_nonneg t) s,
    mul_nonneg (pow_nonneg ht 3) s]

theorem log_pair {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (h : 2 ≤ k ∨ 2 ≤ m) :
    Bulk.residual (k+m) - Bulk.residual k - Bulk.residual m ≤
      log coeff - 3/50*((k:ℝ)+m)/(k*m:ℝ) := by
  rcases h with h|h
  · exact residual_pair h hm
  · rw [Nat.add_comm k m,sub_right_comm,add_comm (k:ℝ),mul_comm (k:ℝ)]
    exact residual_pair h hk

theorem refined {k m : ℕ} {a b h : ℝ}
    (hk : 0 < (k:ℝ)) (hm : 0 < (m:ℝ)) (hh : 0 < h)
    (ha : a=(k:ℝ)/(k+m:ℝ)) (hb : b=(m:ℝ)/(k+m:ℝ))
    (eh : (k:ℝ)*m*h^2=k+m) :
    (peak k m a b)^2 ≤ (coeff*h)^2*(1-saving*h^2) := by
  have kn : 0 < k := Nat.cast_pos.mp hk
  have mn : 0 < m := Nat.cast_pos.mp hm
  have hc : 0 < coeff := by norm_num [coeff]
  have h2 : h^2=((k:ℝ)+m)/(k*m:ℝ) := (eq_div_iff (by positivity)).mpr
    ((mul_comm _ _).trans eh)
  by_cases large : 2 ≤ k ∨ 2 ≤ m
  · have ap : 0 < a := by rw [ha]; positivity
    have bp : 0 < b := by rw [hb]; positivity
    have cn : 0 < ((k+m).choose m:ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m k))
    have hp : 0 < peak k m a b := by unfold peak; positivity
    have f : peak k m a b * exp (3/50*h^2) ≤ coeff*h := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_mul hp.ne' (by positivity),
        log_exp,log_peak k m hk hm hh ha hb eh,log_mul hc.ne' hh.ne',h2,← mul_div_assoc]
      linarith only [log_pair kn mn large]
    have u : h^2 ≤ 2 := by
      have v : 1 ≤ (k:ℝ) := by exact_mod_cast kn
      have w : 1 ≤ (m:ℝ) := by exact_mod_cast mn
      rw [h2,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left v hm.le,mul_le_mul_of_nonneg_left w hk.le]
    have r : 0 ≤ 1-saving*h^2 := by unfold saving;linarith only [u]
    have t := pow_le_pow_left₀ (show 0 ≤ peak k m a b * exp (3/50*h^2) by positivity) f 2
    rw [mul_pow,pow_two (exp _),← exp_add] at t
    have z := mul_le_mul_of_nonneg_left (exp_gain (sq_nonneg h) u) (sq_nonneg (peak k m a b))
    linarith only [z,mul_le_mul_of_nonneg_right t r]
  have u : k=1 := by omega
  have w : m=1 := by omega
  rw [ha,hb,mul_pow coeff,h2,u,w]
  norm_num [peak,saving,coeff,Nat.choose]

end
end Prophet58.Coin
