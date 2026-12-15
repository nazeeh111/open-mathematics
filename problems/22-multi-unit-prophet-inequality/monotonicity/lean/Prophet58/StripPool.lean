import Prophet58.StripTariff
import Prophet58.TrioHinge
import Prophet58.TripleMoment

/-! Exact beta integral and a uniform upper bound. No limit law for
the pooled labels is needed. -/
namespace Prophet58.Strip
noncomputable section
open Real

theorem exp_fee : exp (-(18/5)) ≤ 11/400 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 18/5 by norm_num) 13
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem small_power {N : ℕ} {p : ℝ} (hp : p ≤ 1) (ht : (N:ℝ)*p = 18/5) :
    (1-p)^N ≤ 11/400 := by
  have h : 1-p ≤ exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hp) h N
  rw [← exp_nat_mul,mul_neg,ht] at t
  exact t.trans exp_fee

theorem bracket_fee {N p : ℝ} (hn : 216 ≤ N) (ht : p = 18/5/N) :
    N*(N*p^2+6*p*(1-p)+12*(1-p)^2/(N+1)) ≤ (1164/25)*(1-p) := by
  have n : 0 < N := by linarith only [hn]
  have h : 0 ≤ (1068*N-30672)/(125*N*(N+1)) :=
    div_nonneg (by linarith only [hn]) (by positivity)
  rw [← sub_nonneg,ht]
  apply h.trans_eq
  field_simp
  ring

theorem beta_bound {m : ℕ} {N : ℝ} (he : N = (m:ℝ)+5) (hn : 216 ≤ N) :
    aggregate 2 m (payment N) ≤ 9/250*(1164/25)*(11/400) := by
  have n : 0 < N := by linarith only [hn]
  let p := 18/5/N
  have hp : 0 ≤ p := by unfold p;positivity
  have hu : p ≤ 1 := by rw [show p=18/5/N from rfl,div_le_iff₀ n];linarith only [hn]
  have gt : N*p = 18/5 := mul_div_cancel₀ _ n.ne'
  have a := small_power (N := m+5) hu (by push_cast;rw [← he];exact gt)
  have b := bracket_fee (p := p) hn rfl
  have c := mul_le_mul_of_nonneg_left b (pow_nonneg (sub_nonneg.mpr hu) (m+4))
  rw [← Threshold.supplied,show payment N = (9/250*N) • Pair.squared p from payment_eq n,
    Threshold.supply_mul,Trio.second_hinge _ hp hu,Nat.cast_succ,
    show (m:ℝ)+1+4=N by linarith only [he],show (m:ℝ)+1+5=N+1 by linarith only [he]]
  rw [pow_succ _ (m+4)] at a
  linarith only [a,c]

theorem pooled {m : ℕ} (hm : 211 ≤ m) (C : Calibration 2 m) :
    sumFee (payment (m+5)) C.t + forced C.t / 3 ≤ 81/2000+43/125*deficit C.t := by
  have hn : 216 ≤ (m:ℝ)+5 := by
    linarith only [show (211:ℝ) ≤ m by exact_mod_cast hm]
  have h := allocation hn C.allocated
  rw [C.pool _ (payment_cont _)] at h
  have b : val 3 (2+m+3) ≤ 878/1000 := by
    linarith only [Triple.loss m (by omega)]
  have r : 0 ≤ val 3 (2+m+3) := val_lower (fun L =>
    div_nonneg (online_nonnegative _ _ _) (L.positive.le.trans (prophet_min L _ _)))
  have v := (mul_le_mul_of_nonneg_left (beta_bound (m := m) rfl hn) r).trans
    (mul_le_mul_of_nonneg_right b (by norm_num))
  exact h.trans (add_le_add (v.trans (by norm_num)) le_rfl)

end
end Prophet58.Strip
