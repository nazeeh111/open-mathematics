import Prophet58.RebateTariff
import Prophet58.QuartHinge
import Prophet58.RebateLoss

/-! Exact beta integral and a uniform upper bound. No limit law for
the pooled labels is needed. -/
namespace Prophet58.Rebate
noncomputable section
open Real

theorem exp_fee : exp (-(17/4)) ≤ 1/70 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 17/4 by norm_num) 16
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem small_power {N : ℕ} {p : ℝ} (hp : p ≤ 1) (ht : (N:ℝ)*p = 17/4) :
    (1-p)^N ≤ 1/70 := by
  have h : 1-p ≤ exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hp) h N
  rw [← exp_nat_mul,mul_neg,ht] at t
  exact t.trans exp_fee

theorem bracket_fee {N p : ℝ} (hn : 120 ≤ N) (ht : p = 17/4/N) :
    N*(N*(N-1)/3*p^3+3*N*p^2*(1-p)+12*p*(1-p)^2+
      20*(1-p)^3/(N+1)) ≤ 154*(1-p)^2 := by
  have n : 0 < N := by linarith only [hn]
  have h : 0 ≤ N-120 := sub_nonneg.mpr hn
  have e : 0 ≤ (1354439/2 + 5519839/96*(N-120)+52431/64*(N-120)^2+
        619/192*(N-120)^3)/(N^2*(N+1)) := by positivity
  rw [← sub_nonneg,ht]
  apply e.trans_eq
  field_simp
  ring

theorem beta_bound {m : ℕ} {N : ℝ} (he : N = (m:ℝ)+6) (hn : 120 ≤ N) :
    aggregate 3 m (payment N) ≤ 1/32*154*(1/70) := by
  have n : 0 < N := by linarith only [hn]
  let p := 17/4/N
  have hp : 0 ≤ p := by unfold p;positivity
  have hu : p ≤ 1 := by rw [show p=17/4/N from rfl,div_le_iff₀ n];linarith only [hn]
  have gt : N*p = 17/4 := mul_div_cancel₀ _ n.ne'
  have a := small_power (N := m+6) hu (by push_cast;rw [← he];exact gt)
  have b := bracket_fee (p := p) hn rfl
  have c := mul_le_mul_of_nonneg_left b (pow_nonneg (sub_nonneg.mpr hu) (m+4))
  rw [← Threshold.supplied,show payment N = (1/32*N) • Pair.squared p from payment_eq n,
    Threshold.supply_mul,Quart.second_hinge _ hp hu,Nat.cast_succ,
    show (m:ℝ)+1+5=N by linarith only [he],
    show (m:ℝ)+1+4=N-1 by linarith only [he],show (m:ℝ)+1+6=N+1 by linarith only [he]]
  rw [show m+6=m+4+2 by omega,pow_add] at a
  linarith only [a,c]

theorem pooled (grid : Moment.Jet.cover 8 0 0 2 = true) {m : ℕ} (hm : 114 ≤ m) (C : Calibration 3 m) :
    sumFee (payment (m+6)) C.t + 5*forced C.t/16 ≤ 62/1000+1/3*deficit C.t := by
  have hn : 120 ≤ (m:ℝ)+6 := by
    linarith only [show (114:ℝ) ≤ m by exact_mod_cast hm]
  have h := allocation hn C.allocated
  rw [C.pool _ (payment_cont _)] at h
  have b : val 4 (3+m+3) ≤ 9/10 := by
    have d := C.exact_deficit
    norm_num at d
    linarith only [loss grid hm C,d]
  have r : 0 ≤ val 4 (3+m+3) := val_lower (fun L =>
    div_nonneg (online_nonnegative _ _ _) (L.positive.le.trans (prophet_min L _ _)))
  have v := (mul_le_mul_of_nonneg_left (beta_bound (m := m) rfl hn) r).trans
    (mul_le_mul_of_nonneg_right b (by norm_num))
  exact h.trans (add_le_add (v.trans (by norm_num)) le_rfl)

end
end Prophet58.Rebate
