import Prophet58.BoundaryTest
import Prophet58.PolarTree
import Prophet58.MomentComplete

/-! At the true infimum the excess loss only reduces the allowable
cutoff. The unrestricted bound thus controls the calibrated tree. -/
namespace Prophet58.Affine.Grid
noncomputable section
open Calibration

variable {i m : ℕ}

theorem eligible_actual (hi : 4 ≤ i+1) (hm : 4 ≤ m+2)
    (C : Calibration i m) : Eligible (i+1) (m+2) C.p := by
  have cost := Moment.verified_bound hi hm C
  have price := C.tail_identity
  rw [C.exact_deficit] at cost
  have l : val (i+1) (i+m+3) ≤ 1 - Moment.estimate (i+1) (m+2)/(i+1) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [cost]
  have e : 0 ≤ betaTail i (m+2) C.p :=
    tail_nonneg ⟨C.support.1.le,C.support.2.le⟩
  refine ⟨C.support.1.le,C.support.2,?_⟩
  rw [Nat.add_sub_cancel]
  push_cast
  exact cost.le.trans (price.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (by positivity)) e))

theorem comparison (hi : 4 ≤ i+1) (hm : 4 ≤ m+2)
    (h : Sufficient (i+1) (m+2)) : Drop (i+1) (m+2) := by
  obtain ⟨C⟩ := calibration i m
  have upper := h C.p (eligible_actual hi hm C) (i+1)
  rw [Nat.add_sub_cancel] at upper
  have paid := (Polar.tree_bound C.support.2.le C.fit C.valid).trans upper
  have low := Moment.verified_bound hi hm C
  unfold allowed at paid
  push_cast at paid
  apply transfer C
  unfold saving
  linarith only [paid,low]

end
end Prophet58.Affine.Grid
