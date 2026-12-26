import Prophet58.MarginClamp

/-! A finite formula for the price of a hinge, including the two
terminal contributions subtracted at the support cut. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold Calibration Affine
set_option maxHeartbeats 700000

def polynomial (i : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 1-p^(i+1)
  | j+1 => polynomial i p j - Beta.norm i j * Beta.dens (i+1) (j+1) p / (j+1:ℝ)

theorem polynomial_eq (i j : ℕ) (p : ℝ) :
    polynomial i p j = betaTail i j p := by
  induction j with
  | zero => rw [polynomial]; linarith only [none_left i p]
  | succ j ih =>
    rw [polynomial,ih]
    have e := next_rejection i j p
    rw [← e,mul_div_cancel_left₀ _ (by positivity : (j+1:ℝ) ≠ 0)]
    ring

def hinge (s x : ℝ) := max 0 (x-s)

theorem hinge_cont (s : ℝ) : Continuous (hinge s) :=
  continuous_const.max (continuous_id'.sub continuous_const)

def call (i j : ℕ) (s q : ℝ) :=
  ((i:ℝ)+1)/((i:ℝ)+j+2) * (polynomial (i+1) s j - polynomial (i+1) q j)
  - s*(polynomial i s j - polynomial i q j)

theorem segment (i j : ℕ) (s q : ℝ) :
    (∫ x in s..q, density i j x) = polynomial i s j - polynomial i q j := by
  rw [polynomial_eq,polynomial_eq]
  have t := density_cont i j
  have aux (p : ℝ) : betaTail i j p = ∫ x in p..(1:ℝ), density i j x := by
    rw [betaTail]
    simp only [density,intervalIntegral.integral_const_mul]
  rw [aux,aux,← intervalIntegral.integral_add_adjacent_intervals
    (t.intervalIntegrable s q) (t.intervalIntegrable q 1),add_sub_cancel_right]

theorem left_density (i j : ℕ) (x : ℝ) :
    density i j x*x = (((i:ℝ)+1)/((i:ℝ)+j+2)) * density (i+1) j x := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  unfold density Beta.dens
  rw [pow_succ x i]
  linarith only [congrArg (fun v : ℝ => v*(x^i*x*(1-x)^j)) (Beta.left_coeff i j)]

theorem hinge_bill (i j : ℕ) {s q : ℝ} (hs : 0 ≤ s) (hq : s ≤ q) :
    bill i j q (hinge s) = call i j s q := by
  have f := (density_cont i j).mul (hinge_cont s)
  have a : (∫ x in (0:ℝ)..s, density i j x * hinge s x) = 0 := by
    rw [intervalIntegral.integral_congr
      (f := fun x : ℝ => density i j x * hinge s x)
      (g := fun _ : ℝ => (0:ℝ)) (fun x hx => ?_)]
    · simp
    rw [uIcc_of_le hs] at hx
    simp only [hinge,max_eq_left (sub_nonpos.mpr hx.2),mul_zero]
  have u : (∫ x in s..q, density i j x * hinge s x) =
      ∫ x in s..q, (((i:ℝ)+1)/((i:ℝ)+j+2))*density (i+1) j x-s*density i j x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hq]
    intro x hx
    simp only [hinge,max_eq_right (sub_nonneg.mpr hx.1),mul_sub,left_density,
      mul_comm s (density i j x)]
  unfold bill call
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (f.intervalIntegrable 0 s) (f.intervalIntegrable s q),a,zero_add,u,
    intervalIntegral.integral_sub
      ((continuous_const.mul (density_cont (i+1) j)).intervalIntegrable _ _)
      ((continuous_const.mul (density_cont i j)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,segment,segment]

end
end Prophet58.Margin
