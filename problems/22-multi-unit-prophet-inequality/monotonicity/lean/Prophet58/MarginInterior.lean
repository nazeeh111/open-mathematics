import Prophet58.MarginRate

/-! A local upper test for a particular pair of budgets, such as
one obtained from the continuous potentials in the unbounded regions.
The allowance e is per rejection. This test has no input involving
a law, a policy or the value of either infimum. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold Calibration

def Interior (k m : ℕ) (b : ℝ) : Prop :=
  ∃ (q R e : ℝ) (g H : ℝ → ℝ) (U : ℕ → ℝ → ℝ),
    q ∈ unit ∧ 1-Moment.estimate (k+1) (m+2)/(k+1:ℝ) ≤ R ∧
    (m+2:ℝ)*R * betaTail k (m+2) q ≤ Moment.estimate (k+1) (m+2) ∧
    Envelope (m+2:ℝ) q (feedback m) g U ∧ 0 ≤ e ∧
    Continuous H ∧ ConvexOn ℝ (Icc 0 q) H ∧ (∀ x ∈ unit, 0 ≤ H x) ∧
    (∀ x, 0 < x → x ≤ q → g x ≤ H x + e*(1-x)) ∧
    U (m+2) (m+2:ℝ) + R*aggregate k m H + e*(m+2:ℝ) ≤ b

variable {k m : ℕ} {b R : ℝ}

theorem interior_rate (C : Calibration k m) (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (hr : 1-Moment.estimate (k+1) (m+2)/(k+1:ℝ) ≤ R) :
    val (k+1) (k+m+3) ≤ R := by
  have f := Moment.verified_bound hk hm C
  rw [C.exact_deficit,mul_comm] at f
  exact (le_sub_comm.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr f.le)).trans hr

theorem Interior.sound (C : Calibration k m) (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (h : Interior k m b) : cost (m+2) C.t ≤ b := by
  obtain ⟨q,R,e,g,H,U,hq,hr,hcap,env,he,hc,hv,hn,hg,hb⟩ := h
  have f := interior_rate C hk hm hr
  have a := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ m+2 by positivity)
  have cut : C.p ≤ q := (cutoff_bound C le_rfl le_rfl hq a
    (hcap.trans_lt (Moment.verified_bound hk hm C))).le
  have rule : Tariff C.p g H e 0 := by
    refine ⟨he,hc,hv.subset (Icc_subset_Icc le_rfl cut) (convex_Icc _ _),
      fun x u v => hg x u (v.trans cut),?_⟩
    intro x h1 h2
    rw [zero_mul]
    exact hn x ⟨C.support.1.le.trans h1,h2⟩
  have fees := charge rule C.pool C.prices
  rw [zero_mul,add_zero] at fees
  have agg : 0 ≤ aggregate k m H := by
    unfold aggregate
    exact mul_nonneg (by positivity) (mul_nonneg (norm_pos _ _).le
      (intervalIntegral.integral_nonneg zero_le_one
        (fun x hx => mul_nonneg (weight_pos k (m+1) hx) (hn x hx))))
  have z := cost_le (tighten env cut) C.valid (by push_cast; exact le_rfl)
  linarith only [z,fees,hb,mul_le_mul_of_nonneg_right f agg]

theorem Interior.gap (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (u : b ≤ Affine.allowed (k+1) (m+2)) (h : Interior k m b) :
    Strict (k+1) (k+m+2) := by
  obtain ⟨C⟩ := calibration k m
  by_contra e
  exact (not_le.mpr (excess hk hm u e C)) (sound C hk hm h)

end
end Prophet58.Margin
