import Comparison.Diagonal

/-! An optimal label assignment is supported on Bellman contacts
at every interior state. Strict price separation orders the means,
even if several labels occur at one state. -/
namespace Prophet58.Threshold.Matched
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

variable {k m : ℕ} {A : Maximizer k m} {B : Balanced A} (R : Matched B)

theorem interior_rate (j b : ℕ) : (R.labels j (b+1)).rate ∈ Ioo (0:ℝ) 1 :=
  ⟨R.rate_pos _,(R.rate_cap _ (lt_min (Nat.succ_pos _) (Nat.succ_pos _))).trans_lt R.cap_strict⟩

theorem other_cell (P : Label) (j b : ℕ) :
    P.avg A.f ≤ cell (matrix A.f) j b P.rate := by
  rw [← average_cell]
  exact integral_mono_ae (P.finite A.cont) (P.finite (cells (matrix A.f) j b).continuous)
    (P.support.mono (fun x hx => supports A.cont j b j le_rfl b le_rfl x hx))

def waste (j b : ℕ) := dp A.f (j+b) j - policy R.labels j b A.f

theorem waste_step (j b : ℕ) :
    R.waste (j+1) (b+1) =
      cell (matrix A.f) j (b+1) (R.labels j (b+1)).rate - (R.labels j (b+1)).avg A.f +
      mix (R.labels j (b+1)).rate (R.waste j (b+1)) (R.waste (j+1) b) := by
  unfold waste
  rw [policy,join,cell_matrix,line,show j+(b+1)=j+1+b by omega]
  unfold mix
  ring

theorem waste_nonneg (j b : ℕ) : 0 ≤ R.waste j b := by
  induction j generalizing b with
  | zero => simp only [waste,policy,slot_zero,sub_zero,le_refl]
  | succ j ih =>
    induction b with
    | zero =>
      have h := other_cell (A:=A) (R.labels j 0) j 0
      rw [cell,le_div_iff₀' (by positivity),matrix] at h
      rw [waste,policy]
      exact sub_nonneg.mpr h
    | succ b ib =>
      rw [waste_step]
      have p := R.interior_rate j b
      exact add_nonneg (sub_nonneg.mpr (other_cell _ _ _))
        (add_nonneg (mul_nonneg p.1.le (ih _)) (mul_nonneg (sub_nonneg.mpr p.2.le) ib))

theorem waste_root : R.waste (k+1) (m+1) = 0 := by
  have w := R.total ⟨A.f,A.cont⟩
  change supply k m A.f = supply k m A.f * policy R.labels (k+1) (m+1) A.f at w
  have z : policy R.labels (k+1) (m+1) A.f = 1 :=
    mul_left_cancel₀ A.fee_pos.ne' (w.symm.trans (mul_one _).symm)
  rw [waste,z]
  exact sub_eq_zero.mpr A.root

theorem equality_step {j b : ℕ} (h : R.waste (j+1) (b+1) = 0) :
    R.waste j (b+1) = 0 ∧ R.waste (j+1) b = 0 ∧
      cell (matrix A.f) j (b+1) (R.labels j (b+1)).rate = (R.labels j (b+1)).avg A.f := by
  have p := R.interior_rate j b
  have pos := sub_pos.mpr p.2
  have r := R.waste_nonneg j (b+1)
  have s := R.waste_nonneg (j+1) b
  have t := other_cell (A:=A) (R.labels j (b+1)) j (b+1)
  rw [waste_step,mix] at h
  have zl : (R.labels j (b+1)).rate * R.waste j (b+1) = 0 := by
    linarith only [h,t,mul_nonneg p.1.le r,mul_nonneg pos.le s]
  have zr : (1-(R.labels j (b+1)).rate) * R.waste (j+1) b = 0 := by
    linarith only [h,t,zl,mul_nonneg pos.le s]
  exact ⟨(mul_eq_zero.mp zl).resolve_left p.1.ne',
    (mul_eq_zero.mp zr).resolve_left pos.ne', by linarith only [h,zl,zr]⟩

theorem equality_at {j b : ℕ} (hj : j ≤ k) (hb : b ≤ m) :
    R.waste (j+1) (b+1) = 0 := by
  have col : ∀ t : ℕ, t ≤ m → R.waste (k+1) (t+1) = 0 := by
    intro t e
    induction e using Nat.decreasingInduction with
    | self => exact R.waste_root
    | of_succ t _ ih => exact (R.equality_step ih).2.1
  induction hj using Nat.decreasingInduction with
  | self => exact col b hb
  | of_succ j _ ih => exact (R.equality_step ih).1

theorem monotone {j l b : ℕ} (jl : j ≤ l) (lk : l ≤ k) (bm : b ≤ m) :
    (R.labels j (b+1)).rate ≤ (R.labels l (b+1)).rate := by
  rcases jl.eq_or_lt with h|h
  · subst l
    exact le_rfl
  have f := (R.equality_step (R.equality_at (jl.trans lk) bm)).2.2.le.trans
    (other_cell (R.labels j (b+1)) l (b+1))
  have g := (R.equality_step (R.equality_at lk bm)).2.2.le.trans
    (other_cell (R.labels l (b+1)) j (b+1))
  have v := A.diagonal R.cap_strict h b
  by_contra! z
  have u := mul_pos (sub_pos.mpr v) (sub_pos.mpr z)
  unfold Maximizer.slope at u
  simp only [cell_matrix,line,mix] at f g
  linarith only [f,g,u]

#print axioms monotone
end
end Prophet58.Threshold.Matched
