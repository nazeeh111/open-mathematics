import Prophet58.BoundaryGeomOriginal
import Prophet58.AffineTail

/-! The cutoff equation in binomial form. The integral in the
calibration determines a unique threshold in the open unit interval. -/
namespace Prophet58.Geom
noncomputable section
open Set Calibration Threshold
set_option maxHeartbeats 850000

private theorem one (p : ℝ) (m : ℕ) : betaTail 0 m p = (1-p)^(m+1) := by
  induction m with
  | zero =>
    have h := Affine.none_left 0 p
    rw [pow_one] at h ⊢
    linarith only [h]
  | succ m ih =>
    have h := Affine.next_rejection 0 m p
    rw [Beta.norm_flip 0 m,Beta.norm_zero,ih,Beta.dens,pow_one] at h
    apply mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    rw [pow_succ (1-p) (m+1)]
    linarith only [h]

private theorem branch (p : ℝ) (k m : ℕ) :
    betaTail (k+1) (m+1) p =
      mix (1-p) (betaTail (k+1) m p) (betaTail k (m+1) p) := by
  have a := Affine.next_rejection (k+1) m p
  have b := Affine.next_selection k (m+1) p
  rw [Beta.dens,pow_succ p (k+1)] at a
  rw [Beta.dens,pow_succ (1-p) (m+1)] at b
  have c : Beta.norm (k+1) m*((k:ℝ)+1) = Beta.norm k (m+1)*((m:ℝ)+1) :=
    (Beta.left_coeff k m).trans (Beta.coefficient k m).symm
  apply mul_left_cancel₀ (show ((k:ℝ)+1)*((m:ℝ)+1) ≠ 0 by positivity)
  unfold mix
  linarith only [congrArg (fun z => z*(((k:ℝ)+1)*(1-p))) a,
    congrArg (fun z => z*(((m:ℝ)+1)*p)) b,
    congrArg (fun z => z*(p^(k+1)*p*((1-p)^(m+1)*(1-p)))) c]

private theorem race (p : ℝ) (k m : ℕ) :
    betaTail k m p = overrun (1-p) (m+1) (k+1) := by
  induction k generalizing m with
  | zero =>
    rw [one]
    induction m with
    | zero => simp only [overrun,mix,Nat.zero_add,pow_one,mul_one,mul_zero,add_zero]
    | succ m ih =>
      have z : overrun (1-p) (m+1+1) 0 = 0 := by rw [overrun]
      rw [overrun,z,mix,← ih,pow_succ _ (m+1)]
      ring
  | succ k ih =>
    induction m with
    | zero =>
      have a := Affine.none_left (k+1) p
      have b := Affine.none_left k p
      have z : overrun (1-p) 0 (k+1+1) = 1 := by rw [overrun]
      rw [overrun,z,mix,← ih 0]
      rw [pow_succ p (k+1)] at a
      linarith only [a,congrArg (fun z => z*p) b]
    | succ m ir =>
      rw [branch,ir,ih (m+1)]
      conv => rhs; rw [overrun]

theorem beta_binomial (p : ℝ) (k m : ℕ) :
    betaTail k m p = short (1-p) (k+m+1) (k+1) := by
  rw [race,overrun_formula _ _ _ (by omega),show m+1+(k+1)-1=k+m+1 by omega]

theorem tail_strict {p q : ℝ} (hp : 0 < p) (h : p < q) (hq : q < 1) (k m : ℕ) :
    betaTail k m q < betaTail k m p := by
  apply mul_lt_mul_of_pos_left _ (norm_pos _ _)
  have c := dens_cont k m
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable p q)
    (c.intervalIntegrable q 1)]
  apply lt_add_of_pos_left
  refine intervalIntegral.integral_pos h c.continuousOn ?_ ?_
  · intro x hx
    exact weight_pos k m ⟨hp.le.trans hx.1.le,hx.2.trans hq.le⟩
  exact ⟨p,⟨le_rfl,h.le⟩,mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr (h.trans hq)) _)⟩

end
end Prophet58.Geom
