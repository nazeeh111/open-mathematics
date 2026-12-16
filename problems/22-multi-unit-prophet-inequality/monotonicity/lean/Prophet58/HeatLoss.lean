import Prophet58.MomentLoss

/-! The loss component in the range of the Gaussian estimate. -/
namespace Prophet58.Heat
noncomputable section
open Real
variable {k m : ℕ} {K M a h : ℝ}

theorem enough (hk : 0 < K) (hm : 0 < M) (hh : 0 < h) (hu : h ≤ 1/50)
    (hs : K*M*h^2=K+M) : 2500 ≤ K ∧ 2500 ≤ M := by
  have u := pow_le_pow_left₀ hh.le hu 2
  constructor
  · have v : 1 ≤ K*h^2 := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [hs,hk]
    linarith only [v,mul_le_mul_of_nonneg_left u hk.le]
  · have v : 1 ≤ M*h^2 := by
      apply le_of_mul_le_mul_left _ hk
      linarith only [hs,hm]
    linarith only [v,mul_le_mul_of_nonneg_left u hm.le]

theorem loss_bound (grid : Moment.Jet.cover 8 0 0 2 = true)
    (C : Calibration k m) (hh : 0 < h) (hu : h ≤ 1/50)
    (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ)) :
    15265/100000+1175/10000*((1-rate k m)*h)-103/1000*h^2 < h*deficit C.t := by
  have hk : 0 < (k+1:ℝ) := by positivity
  have hm : 0 < (m+2:ℝ) := by positivity
  have j := enough hk hm hh hu hs
  have k4 : 4 ≤ k+1 := by
    exact_mod_cast (show (4:ℝ) ≤ k+1 by linarith only [j.1])
  have m4 : 4 ≤ m+2 := by
    exact_mod_cast (show (4:ℝ) ≤ m+2 by linarith only [j.2])
  have u := Moment.loss grid C k4 m4 hh hs rfl rfl rfl
  have v := mul_pos (mul_pos (rate_bounds k m).1 (sub_pos.mpr (rate_bounds k m).2))
    (sq_pos_of_pos hh)
  unfold Moment.target at u
  linarith only [u,v,sq_nonneg ((1-rate k m)*h)]

end
end Prophet58.Heat
