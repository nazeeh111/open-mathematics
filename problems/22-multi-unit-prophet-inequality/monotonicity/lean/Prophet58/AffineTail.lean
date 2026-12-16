import Prophet58.Tail
import Prophet58.Supply

/-! Two recurrences for the normalized beta tail, including its
monotonicities in the threshold and in the number of selections. -/
namespace Prophet58.Affine
noncomputable section
open MeasureTheory Set Calibration Threshold

private def I (k m : ℕ) (p : ℝ) := ∫ x in p..(1:ℝ), Beta.dens k m x

private theorem relation (k m : ℕ) (p : ℝ) :
    ((m:ℝ)+1)*I k m p-((k:ℝ)+m+2)*I k (m+1) p =
      Beta.dens (k+1) (m+1) p := by
  let g := fun x => ((k:ℝ)+m+2)*Beta.dens k (m+1) x
  let h := fun x => ((m:ℝ)+1)*Beta.dens k m x
  have cg : Continuous g := continuous_const.mul (dens_cont _ _)
  have ch : Continuous h := continuous_const.mul (dens_cont _ _)
  have eg := cg.intervalIntegrable (μ := volume) p 1
  have eh := ch.intervalIntegrable (μ := volume) p 1
  have t : (∫ x in p..(1:ℝ), g x-h x) = 0-Beta.dens (k+1) (m+1) p := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Beta.dens (k+1) (m+1)) (fun x _ => Beta.mass_deriv k m x) (eg.sub eh)]
    simp [Beta.dens]
  rw [intervalIntegral.integral_sub eg eh] at t
  unfold g h at t
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at t
  unfold I
  linarith only [t]

private theorem divide (k m : ℕ) (p : ℝ) :
    I k (m+1) p + I (k+1) m p = I k m p := by
  unfold I
  rw [← intervalIntegral.integral_add
    ((dens_cont k (m+1)).intervalIntegrable _ _) ((dens_cont (k+1) m).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [Beta.dens,pow_succ]
  ring

theorem next_rejection (k m : ℕ) (p : ℝ) :
    ((m:ℝ)+1)*(betaTail k m p-betaTail k (m+1) p) =
      Beta.norm k m*Beta.dens (k+1) (m+1) p := by
  change ((m:ℝ)+1)*(Beta.norm k m*I k m p-Beta.norm k (m+1)*I k (m+1) p) = _
  rw [← relation]
  linarith only [congrArg (fun u : ℝ => u*I k (m+1) p) (Beta.coefficient k m)]

theorem next_selection (k m : ℕ) (p : ℝ) :
    ((k:ℝ)+1)*(betaTail (k+1) m p-betaTail k m p) =
      Beta.norm k m*Beta.dens (k+1) (m+1) p := by
  change ((k:ℝ)+1)*(Beta.norm (k+1) m*I (k+1) m p-Beta.norm k m*I k m p) = _
  rw [← relation]
  linarith only [congrArg (fun u : ℝ => u*I (k+1) m p) (Beta.left_coeff k m),
    congrArg (fun u : ℝ => (k+m+2:ℝ)*Beta.norm k m*u) (divide k m p)]

variable {k j m : ℕ} {p q : ℝ}

theorem tail_mono (h : k ≤ j) (hp : p ∈ unit) : betaTail k m p ≤ betaTail j m p := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine ih.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_
      (show 0 < (j:ℝ)+1 by positivity)))
    rw [next_selection]
    exact mul_nonneg (norm_pos _ _).le (weight_pos _ _ hp)

theorem tail_nonneg (hp : p ∈ unit) : 0 ≤ betaTail k m p := by
  refine mul_nonneg (norm_pos _ _).le (intervalIntegral.integral_nonneg hp.2 ?_)
  intro x hx
  exact weight_pos _ _ ⟨hp.1.trans hx.1,hx.2⟩

theorem tail_anti (l : 0 ≤ q) (h : q ≤ p) (u : p ≤ 1) :
    betaTail k m p ≤ betaTail k m q := by
  refine mul_le_mul_of_nonneg_left ?_ (norm_pos _ _).le
  have c := dens_cont k m
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable q p)
    (c.intervalIntegrable p 1)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg h
    (fun x hx => weight_pos _ _ ⟨l.trans hx.1,hx.2.trans u⟩))

theorem none_left (k : ℕ) (p : ℝ) : 1-betaTail k 0 p=p^(k+1) := by
  have c : Continuous (fun x : ℝ => x^k) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := volume) 0 p) (c.intervalIntegrable p 1)
  rw [Beta.power_scale k p] at h
  simp only [betaTail,Beta.norm_zero,Beta.dens,pow_zero,mul_one]
  linarith only [congrArg (fun z : ℝ => (k+1:ℝ)*z) h,Beta.unit_power k,
    congrArg (fun z : ℝ => p^(k+1)*z) (Beta.unit_power k)]

end
end Prophet58.Affine
