import Prophet58.MomentLoss

/-! Bound the stopped loss uniformly in the four-slot tail. -/
namespace Prophet58.Rebate
noncomputable section
open Real

theorem floor_estimate {M : ℝ} (hm : 116 ≤ M) : 404/1000 < Moment.estimate 4 M := by
  let D := √(4*M/(4+M))
  have mp : 0 < M := by linarith
  have lo : 983/500 ≤ D := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [hm]
  have hi : D ≤ 2 := by
    rw [show D = √(4*M/(4+M)) by rfl,Real.sqrt_le_iff]
    exact ⟨by norm_num,by rw [div_le_iff₀ (by positivity)];linarith⟩
  have dp : 0 < D := by linarith
  have d : D/M ≤ 69/4000 := (div_le_iff₀ mp).mpr (by linarith only [hm,hi])
  have e : D/4 ≤ 1/2 := by linarith only [hi]
  have s : 2056/10000 ≤ Moment.target (D/M) (D/4) := by
    unfold Moment.target
    linarith only [lo,
      mul_self_le_mul_self (by positivity) e,
      mul_le_mul d e (by positivity) (by norm_num),
      mul_self_le_mul_self (by positivity) d]
  change 404/1000 < D*Moment.target (D/M) (D/4)
  exact lt_of_lt_of_le (by norm_num : (404:ℝ)/1000 < 983/500*(2056/10000))
    (mul_le_mul lo s (by norm_num) dp.le)

theorem loss (grid : Moment.Jet.cover 8 0 0 2 = true)
    {m : ℕ} (hm : 114 ≤ m) (C : Calibration 3 m) :
    404/1000 < deficit C.t := by
  have e := Moment.estimate_bound grid (by decide : 4 ≤ 3+1) (by omega) C
  norm_num at e
  apply lt_trans _ e
  exact floor_estimate (by linarith only [show (114:ℝ) ≤ m by exact_mod_cast hm])

end
end Prophet58.Rebate
