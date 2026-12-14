import Prophet58.PairTariff
import Prophet58.Statement

/-!
All two-selection comparisons with at least 256 observations at
the longer horizon. Both costs and moments are inside the proof.
-/
namespace Prophet58.Pair
noncomputable section
open Real

theorem exp_fee : exp (-(23/10)) ≤ 1003/10000 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 23/10 by norm_num) 13
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem small_power {N : ℕ} {p : ℝ} (hp : p ≤ 1) (ht : (N:ℝ)*p = 23/10) :
    (1-p)^N ≤ 1003/10000 := by
  have h : 1-p ≤ exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hp) h N
  rw [← exp_nat_mul,mul_neg,ht] at t
  exact t.trans exp_fee

theorem bracket_fee {N p : ℝ} (hn : 0 < N) (ht : N*p=23/10) :
    N/10*(6*(1-p)/(N+1)+2*p) ≤ 106/100 := by
  have h : N*(1-p)/(N+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  rw [show N/10*(6*(1-p)/(N+1)+2*p) = 6/10*(N*(1-p)/(N+1)) + N*p/5 by ring]
  linarith only [ht,h]

theorem fee_bound {m : ℕ} (hm : 252 ≤ m) (C : Calibration 1 m) :
    sumFee (fee (horizon m)) C.t ≤ 895/10000 := by
  have h := charge (fee_rule (pos m) C.p) C.pool C.prices
  have hn := pos m
  let p := 23/10/horizon m
  have mp : horizon m*p = 23/10 := mul_div_cancel₀ _ hn.ne'
  have p0 : 0 ≤ p := by unfold p; positivity
  have p1 : p ≤ 1 := by
    rw [show p=23/10/horizon m by rfl,div_le_iff₀ hn,horizon]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have a := small_power (N := m+4) p1 (by push_cast;exact mp)
  have b := bracket_fee hn mp
  have g : Threshold.supply 1 (m+1) (fee (horizon m)) ≤ 1003/10000*(106/100) := by
    rw [show fee (horizon m) = (horizon m/10) • squared p from fee_eq hn,
      Threshold.supply_mul,second_hinge _ p0 p1,Nat.cast_succ]
    rw [show (m:ℝ)+1+4=horizon m+1 by unfold horizon;ring,mul_left_comm]
    exact mul_le_mul a b
      (by have t := sub_nonneg.mpr p1; positivity) (by norm_num)
  rw [zero_mul,zero_mul,add_zero,add_zero,← Threshold.supplied] at h
  have v := rate_bound m hm
  have d := (mul_le_mul_of_nonneg_left g v.1).trans
    (mul_le_mul_of_nonneg_right v.2 (by norm_num))
  exact h.trans (d.trans (by norm_num))

theorem slack {m : ℕ} (hm : 252 ≤ m) (C : Calibration 1 m) :
    1/500 < deficit C.t-cost (m+2) C.t := by
  have e := net_bound hm C
  have u := C.exact_deficit
  unfold net at e
  norm_num at u
  linarith only [e,fee_bound hm C,forced_bound hm C,u,loss m hm]

theorem tail {m : ℕ} (hm : 252 ≤ m) :
    requested 2 (1+m+2) ≤ val 2 (1+m+2) - val 2 (1+m+3) := by
  obtain ⟨C⟩ := calibration 1 m
  have d : scale 1 m ≤ 19/10 := by
    rw [scale,sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact C.positive_margin (le_trans (by linarith only [d]) (slack hm C).le)

theorem original_tail {T : ℕ} (h : 255 ≤ T) :
    requested 2 T ≤ IID.ratioInf 2 T - IID.ratioInf 2 (T+1) := by
  rw [IID.original (show 2 ≤ T by omega),IID.original (show 2 ≤ T+1 by omega)]
  obtain ⟨m,hm,e⟩ : ∃ m : ℕ, 252 ≤ m ∧ T=1+m+2 :=
    ⟨T-3,by omega,by omega⟩
  rw [e]
  exact tail hm

end
end Prophet58.Pair
