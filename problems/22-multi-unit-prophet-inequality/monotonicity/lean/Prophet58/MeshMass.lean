import Prophet58.OneChange

/-! Exact masses for an interval in the one-slot beta calculation. -/

namespace Prophet58.Mesh
noncomputable section
open Set Threshold

def density (m : ℕ) (x : ℝ) := ((m:ℝ)+2)*(m+1:ℝ)*(1-x)^m

def area (m : ℕ) (l r : ℝ) (f : ℝ → ℝ) :=
  ∫ x in (1-r)..(1-l), density m x * f x

def line (u v p : ℝ) := u - (1-p)*v

def total (m : ℕ) (s : ℝ) := ((m:ℝ)+2)*s^(m+1)
def rejected (m : ℕ) (s : ℝ) := ((m:ℝ)+1)*s^(m+2)

theorem line_cont (u v : ℝ) : Continuous (line u v) := by unfold line; fun_prop
theorem density_cont (m : ℕ) : Continuous (density m) := by unfold density; fun_prop

theorem area_full (m : ℕ) (f : ℝ → ℝ) : area m 0 1 f = supply 0 m f := by
  rw [area,sub_zero,sub_self,One.supply_one,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold density
  ring

theorem area_add (m : ℕ) (l t r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    area m l t f + area m t r f = area m l r f := by
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (((density_cont m).mul hf).intervalIntegrable _ _)
    (((density_cont m).mul hf).intervalIntegrable _ _)

theorem area_mono (m : ℕ) {l r : ℝ} (hl : 0 ≤ l) (e : l ≤ r) (hr : r ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ unit, l ≤ 1-p → 1-p ≤ r → f p ≤ g p) :
    area m l r f ≤ area m l r g := by
  refine intervalIntegral.integral_mono_on (sub_le_sub_left e 1)
    (((density_cont m).mul hf).intervalIntegrable _ _)
    (((density_cont m).mul hg).intervalIntegrable _ _) ?_
  intro p hp
  have u : p ∈ unit := ⟨(sub_nonneg.mpr hr).trans hp.1,hp.2.trans (sub_le_self _ hl)⟩
  have w : 0 ≤ 1-p := sub_nonneg.mpr u.2
  exact mul_le_mul_of_nonneg_left (h p u (by linarith only [hp.2]) (by linarith only [hp.1]))
    (by unfold density; positivity)

theorem power_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-t)^(m+1)) (-((m:ℝ)+1)*(1-x)^m) x := by
  convert ((hasDerivAt_id' x).const_sub 1).pow (m+1) using 1
  simp
  ring

theorem primitive (m : ℕ) (u v x : ℝ) :
    HasDerivAt (fun p => rejected m (1-p)*v-total m (1-p)*u)
      (density m x * line u v x) x := by
  unfold rejected total density line
  convert (((power_deriv (m+1) x).const_mul (m+1:ℝ)).mul_const v).sub
    (((power_deriv m x).const_mul (m+2:ℝ)).mul_const u) using 1
  rw [pow_succ _ m,Nat.cast_succ]
  ring

theorem area_line (m : ℕ) (l r u v : ℝ) :
    area m l r (line u v) =
      (total m r-total m l)*u-(rejected m r-rejected m l)*v := by
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 1-r) (b := 1-l)
    (f' := fun x => density m x * line u v x) (fun x _ => primitive m u v x)
    (((density_cont m).mul (line_cont u v)).intervalIntegrable _ _)
  rw [area,a,sub_sub_cancel,sub_sub_cancel]
  ring

end
end Prophet58.Mesh
