import Prophet58.HeatKernel

/-! Uniform density bounds and domination of both terminal payoffs. -/
namespace Prophet58.Heat
noncomputable section
open Real Set Bulk.Normal

theorem first_bound (t : ℝ) : |t| * height t ≤ 246/1000 := by
  have a : t^2 ≤ exp (t^2)/exp 1 := by
    rw [← Real.exp_sub]
    linarith only [Real.add_one_le_exp (t^2-1)]
  rw [le_div_iff₀ (exp_pos _)] at a
  have h : (2/5:ℝ)^2*t^2 ≤ (246/1000:ℝ)^2*exp (t^2) := by
    linarith only [a,sq_nonneg t,mul_le_mul_of_nonneg_right exp_one_gt_d9.le (sq_nonneg t)]
  rw [height,exp_neg,← one_div,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_le_iff₀ (exp_pos _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_abs,← exp_nat_mul,show (2:ℕ)*(t^2/2:ℝ)=t^2 by push_cast;ring]
  linarith only [h]

theorem second_bound (t : ℝ) : |t^2-1| * height t ≤ 2/5 := by
  have a : t^2-1 ≤ exp (t^2/2) := by
    rw [show t^2/2=t^2/4+t^2/4 by ring,exp_add]
    have h := Real.add_one_le_exp (t^2/4)
    linarith only [mul_self_le_mul_self (by positivity) h,sq_nonneg (t^2-4)]
  have b : |t^2-1| ≤ exp (t^2/2) := abs_le.mpr ⟨by
    linarith only [sq_nonneg t,Real.add_one_le_exp (t^2/2)],a⟩
  rw [height,exp_neg,← one_div,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_le_iff₀ (exp_pos _)]
  linarith only [b]

variable {r : ℝ}
theorem phi_nn (hr : 0 < r) (x : ℝ) : 0 ≤ phi r x :=
  (div_pos (height_pos _) hr).le

theorem phi_bound (hr : 0 < r) (x : ℝ) : phi r x ≤ 2/5/r :=
  div_le_div_of_nonneg_right (height_bound _) hr.le

theorem slope_bound (r : ℝ) (x : ℝ) : |slope r x| ≤ 246/1000/r^2 := by
  rw [slope,abs_div,abs_mul,abs_neg,abs_of_pos (height_pos _),abs_of_nonneg (sq_nonneg r)]
  exact div_le_div_of_nonneg_right (first_bound _) (sq_nonneg _)

theorem bend_bound (hr : 0 < r) (x : ℝ) : |bend r x| ≤ 2/5/r^3 := by
  rw [bend,abs_div,abs_mul,abs_of_pos (height_pos _),abs_of_pos (by positivity : 0 < r^3)]
  exact div_le_div_of_nonneg_right (second_bound _) (by positivity)

theorem call_zero (r : ℝ) : call r 0 = 2/5*r := by
  simp [call,height,mul_comm]

theorem terminal (hr : 0 < r) (x : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    x*u ≤ call r x := by
  let t := inverse u
  have ht : point t=u := (represent hu.1 hu.2).2
  let F := fun y => call r y-y*u
  have d (y : ℝ) : HasDerivAt F (point (y/r)-u) y := by
    simpa only [one_mul] using (call_x hr y).sub ((hasDerivAt_id' y).mul_const u)
  have base : 0 ≤ F (t*r) := by
    unfold F call
    rw [mul_div_cancel_right₀ _ hr.ne',ht,add_sub_cancel_left]
    exact (mul_pos hr (height_pos _)).le
  refine sub_nonneg.mp (base.trans ?_)
  rcases le_total (t*r) x with h|h
  · exact Bulk.Normal.order d h (fun y hy => sub_nonneg.mpr
      (ht.ge.trans (point_strict.monotone ((le_div_iff₀ hr).mpr hy.1))))
  have neg := Bulk.Normal.order (fun y => (d y).neg) h (fun y hy => neg_nonneg.mpr
    (sub_nonpos.mpr ((point_strict.monotone ((div_le_iff₀ hr).mpr hy.2)).trans ht.le)))
  exact neg_le_neg_iff.mp neg

end
end Prophet58.Heat
