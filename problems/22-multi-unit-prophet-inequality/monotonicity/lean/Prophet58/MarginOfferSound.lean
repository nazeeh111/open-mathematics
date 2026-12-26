import Prophet58.MarginHinge
import Prophet58.MarginError

/-! End-to-end use of a paid pair of knots. Each certificate checks
a finite interval of selection budgets at a common rejection budget. -/
namespace Prophet58.Margin.Offer
noncomputable section
open Affine Affine.Grid

variable {i k m l q s c : ℕ} {d : Data}

theorem paid_interval (h : check k m l q s c d = true)
    (lo : l ≤ i+1) (hi : i ≤ k) : Drop (i+1) (m+2) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨len,kl⟩,ml⟩,charge⟩,pc⟩,grid⟩,bound⟩ := h
  obtain ⟨C⟩ := calibration i m
  have profit := Moment.verified_bound (kl.trans lo) ml C
  have t := margin_all (by omega : 0 < l) lo ml charge
  push_cast at t
  apply Affine.transfer C
  have positive := div_pos (size_pos (by positivity : 0 < (i+1:ℝ))
    (by positivity : 0 < (m+2:ℝ))) (by norm_num : (0:ℝ) < 400)
  unfold allowed at t
  have lost : c/(S:ℝ) < deficit C.t := by linarith only [profit,t,positive]
  have cost := charge_sound C grid len hi pc bound lost
  unfold saving
  linarith only [profit,cost,t]

theorem scaled (h : check k m l q s c d = true)
    (lo : l ≤ i+1) (hi : i ≤ k) : Strict (i+1) (i+m+2) := by
  apply Affine.scale_gap
  apply Affine.original (by omega) (by omega)
  rw [show i+m+2+1-(i+1)=m+2 by omega]
  exact paid_interval h lo hi

end
end Prophet58.Margin.Offer
