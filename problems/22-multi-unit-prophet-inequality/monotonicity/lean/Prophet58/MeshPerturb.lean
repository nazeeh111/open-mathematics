import Prophet58.MeshDiff
import Prophet58.MeshCuts

/-! Increasing the scalar parameter by ε lowers the end point
on a uniform mesh by at most ε, down to the boundary trajectory. -/
namespace Prophet58.Mesh
noncomputable section

variable {n i : ℕ} {a b h x y : ℝ}

theorem vary (x a b h : ℝ) :
    update a h x = update b h x+h*(b-a) := by unfold update step;ring

theorem compare_step (hh : 0 ≤ h) (hs : h < 1) (hy : 0 < y)
    (hx : x ≤ 1) (ha : a ≤ b) (hi : x-y ≤ (i:ℝ)*(h*(b-a))) :
    update a h x-update b h y ≤ (i+1:ℝ)*(h*(b-a)) := by
  rw [vary x a b h]
  rcases le_total y x with e|e
  · linarith only [hi,contraction b hh hs hy e hx]
  · have pos := sub_pos.mpr hs
    have ne : update b h x ≤ update b h y := by
      rw [update,update,max_eq_right hy.le,step,step]
      have l := Real.rpow_le_rpow (le_max_left (0:ℝ) x) (max_le hy.le e)
        (one_div_pos.mpr pos).le
      linarith only [mul_le_mul_of_nonneg_left l pos.le]
    linarith only [ne,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (mul_nonneg hh (sub_nonneg.mpr ha))]

theorem error_bound (B : Boundary n b) (ha : 0 < a) (hl : a ≤ b) (hi : i ≤ n) :
    orbit a (size n) i-orbit b (size n) i ≤ (i:ℝ)*(size n*(b-a)) := by
  have h := (size_pos B.hn).le
  have s := size_lt B.hn
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have p : 0 < orbit b (size n) i := (B.orbit_anti (i+1) hi).1.trans_lt
      ((B.orbit_anti i (by omega)).2 (by omega))
    rw [orbit,orbit,Nat.cast_succ]
    exact compare_step h s p (orbit_le ha.le h s i)
      hl (ih (by omega))

theorem boundary_shift (B : Boundary n b) (ha : 0 < a) (hl : a ≤ b) :
    orbit a (size n) n ≤ b-a := by
  have g := error_bound B ha hl le_rfl
  have w : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := B.hn;omega)
  rwa [B.zero,sub_zero,← mul_assoc,size,mul_div_cancel₀ _ w.ne',one_mul] at g

end
end Prophet58.Mesh
