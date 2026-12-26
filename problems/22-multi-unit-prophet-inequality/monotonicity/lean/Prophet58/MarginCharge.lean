import Prophet58.MarginClamp

/-! Price a continuous, convex majorant at the largest selection budget
and the smallest rejection budget. Only the part below the proposed
upper cutoff is charged. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold Calibration

variable {i n k m : ℕ} {p q R : ℝ} {H g : ℝ → ℝ}

def price (i n : ℕ) (q R : ℝ) (H : ℝ → ℝ) :=
  R * (((i:ℝ)+n+3)/((n:ℝ)+2) * bill i (n+1) q H)

theorem charge_below (i n : ℕ) (hp : p ∈ unit) (hp' : p < 1)
    (hq : q ∈ unit) (hc : Continuous H) (hu : MonotoneOn H unit)
    (hn : ∀ x ∈ unit, 0 ≤ H x) :
    bill i (n+2) q (clamped H p) ≤
      ((i:ℝ)+n+3)/((n:ℝ)+2) * bill i (n+1) q H := by
  have cp := clamped_cont hp' hc
  have cw : Continuous (fun x => (1-x)*clamped H p x) :=
    (continuous_const.sub continuous_id').mul cp
  have h := change_weight i (n+1) q (clamped H p)
  rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring,
    show (i:ℝ)+(n+1)+2=i+n+3 by ring] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((n:ℝ)+2),h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on hq.1
    (((density_cont i (n+1)).mul cw).intervalIntegrable _ _)
    (((density_cont i (n+1)).mul hc).intervalIntegrable _ _)
  intro x hx
  have u : x ∈ unit := ⟨hx.1,hx.2.trans hq.2⟩
  apply mul_le_mul_of_nonneg_left _ (density_nn i (n+1) u)
  rw [← clamped_bound hp hp' hu hn u]
  exact min_le_left _ _

theorem charge_above (i n : ℕ) (hp : p < 1) (hq : q ≤ 1)
    (cut : p ≤ q) (hc : Continuous H) :
    average i n (clamped H p) = bill i n q (clamped H p) +
      H p/(1-p) * betaTail i n q := by
  have u := (density_cont i n).mul (clamped_cont hp hc)
  unfold average bill
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (u.intervalIntegrable 0 q) (u.intervalIntegrable q 1)]
  congr 1
  unfold betaTail
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hq]
  intro x hx
  simp only [clamped,min_eq_left (cut.trans hx.1),density,mul_comm]

theorem reduced (i n : ℕ) (hp : p ∈ unit) (hp' : p < 1) (hq : q ∈ unit)
    (cut : p ≤ q) (hc : Continuous H) (hu : MonotoneOn H unit)
    (hn : ∀ x ∈ unit, 0 ≤ H x) (hr : 0 ≤ R) :
    R * average i (n+2) (clamped H p) ≤
      price i n q R H + H p/(1-p) * (R * betaTail i (n+2) q) := by
  rw [charge_above i (n+2) hp' hq.2 cut hc,price,mul_add,
    mul_left_comm R (H p/(1-p))]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (charge_below i n hp hp' hq hc hu hn) hr) le_rfl

theorem pooled (C : Calibration k m) (hc : Continuous H)
    (hv : ConvexOn ℝ (Icc 0 C.p) H) (hu : MonotoneOn H unit)
    (hn : ∀ x ∈ unit, 0 ≤ H x) (hpay : ∀ x, 0 < x → x ≤ C.p → g x ≤ H x) :
    sumFee g C.t + H C.p/(1-C.p)*deficit C.t ≤
      (m+2:ℝ)*val (k+1) (k+m+3)*average k (m+2) (clamped H C.p) := by
  have hp : C.p ∈ unit := ⟨C.support.1.le,C.support.2.le⟩
  have a := sub_pos.mpr C.support.2
  have rule := trimming hp.1 C.support.2 (div_nonneg (hn C.p hp) a.le)
    (div_mul_cancel₀ (H C.p) a.ne').symm hc hv hu hpay
  have e := charge rule C.pool C.prices
  rw [aggregate_clamped k m hp C.support.2 hu hn,zero_mul,add_zero] at e
  linarith only [e]

end
end Prophet58.Margin
