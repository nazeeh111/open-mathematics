import Prophet58.PairJump
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An exact primitive for the squared innovation. Parameterizing the
feedback by a unit interval keeps all its exponents integral. -/
namespace Prophet58.Bulk
noncomputable section
open Set

def jump (m : ℕ) (v : ℝ) := 1+passMass m v-takeMass m v

def power (m j : ℕ) (v : ℝ) :=
  ((m:ℝ)+1)*v^(m+j+1)/((m:ℝ)+j+1)

def area (m : ℕ) (v : ℝ) :=
  power m 0 v + (2*((m:ℝ)+1))*power m (m+2) v -
  (2*((m:ℝ)+2))*power m (m+1) v +
  ((m:ℝ)+1)^2*power m (m+2+(m+2)) v -
  (2*((m:ℝ)+1)*((m:ℝ)+2))*power m (m+2+(m+1)) v +
  ((m:ℝ)+2)^2*power m (m+1+(m+1)) v

theorem jump_deriv (m : ℕ) (v : ℝ) :
    HasDerivAt (jump m) (((m:ℝ)+1)*(m+2:ℝ)*v^m*(v-1)) v := by
  unfold jump passMass takeMass
  convert (((hasDerivAt_pow (m+2) v).const_mul ((m:ℝ)+1)).const_add 1).sub
    ((hasDerivAt_pow (m+1) v).const_mul ((m:ℝ)+2)) using 1
  rw [show m+2-1=m+1 by omega,show m+1-1=m by omega,pow_succ _ m]
  push_cast
  ring

theorem jump_anti (m : ℕ) : AntitoneOn (jump m) (Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t _ => (jump_deriv m t).continuousAt.continuousWithinAt
  · exact fun t _ => (jump_deriv m t).differentiableAt.differentiableWithinAt
  intro t ht
  have h : t ∈ Icc (0:ℝ) 1 := interior_subset ht
  rw [(jump_deriv m _).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by positivity) (pow_nonneg h.1 _)) (sub_nonpos.mpr h.2)

theorem jump_range (m : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ jump m v ∧ jump m v ≤ 1 := by
  have l := jump_anti m hv (right_mem_Icc.mpr zero_le_one) hv.2
  have u := jump_anti m (left_mem_Icc.mpr zero_le_one) hv hv.1
  have a : jump m 1 = 0 := by simp [jump,takeMass,passMass];ring
  have b : jump m 0 = 1 := by simp [jump,takeMass,passMass]
  exact ⟨a ▸ l,b ▸ u⟩

theorem power_deriv (m j : ℕ) (v : ℝ) :
    HasDerivAt (power m j) (((m:ℝ)+1)*v^m*v^j) v := by
  unfold power
  convert ((hasDerivAt_pow (m+j+1) v).const_mul ((m:ℝ)+1)).div_const
    ((m:ℝ)+j+1) using 1
  rw [show m+j+1-1=m+j by omega,pow_add]
  push_cast
  field_simp
  ring

theorem area_deriv (m : ℕ) (v : ℝ) :
    HasDerivAt (area m) (((m:ℝ)+1)*v^m*(jump m v)^2) v := by
  unfold area
  have a := (power_deriv m 0 v).add ((power_deriv m (m+2) v).const_mul (2*((m:ℝ)+1)))
  have b := a.sub ((power_deriv m (m+1) v).const_mul (2*((m:ℝ)+2)))
  have c := b.add ((power_deriv m (m+2+(m+2)) v).const_mul (((m:ℝ)+1)^2))
  have d := c.sub ((power_deriv m (m+2+(m+1)) v).const_mul (2*((m:ℝ)+1)*((m:ℝ)+2)))
  convert d.add ((power_deriv m (m+1+(m+1)) v).const_mul (((m:ℝ)+2)^2)) using 1
  rw [pow_add v (m+2) (m+2),pow_add v (m+2) (m+1),pow_add v (m+1) (m+1)]
  unfold jump takeMass passMass
  ring

theorem area_zero (m : ℕ) : area m 0 = 0 := by simp [area,power]

theorem area_change (m : ℕ) {u v s : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hs : v ≤ s) (h : s ≤ 1) :
    (v^(m+1)-u^(m+1))*jump m s ^ 2 ≤ area m v-area m u := by
  let F := fun t => area m t-t^(m+1)*jump m s ^ 2
  have d (t : ℝ) : HasDerivAt F
      (((m:ℝ)+1)*t^m*((jump m t)^2-(jump m s)^2)) t := by
    unfold F
    convert (area_deriv m t).sub ((hasDerivAt_pow (m+1) t).mul_const (jump m s ^ 2)) using 1
    rw [show m+1-1=m by omega]
    push_cast
    ring
  have f : MonotoneOn F (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht : t ∈ Icc 0 s := interior_subset ht
    have a : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans ht.2,h⟩
    have b := jump_anti m ⟨ht.1,ht.2.trans h⟩ a ht.2
    rw [(d _).deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _))
      (sub_nonneg.mpr (pow_le_pow_left₀ (jump_range m a).1 b 2))
  have e := f ⟨hu,hv.trans hs⟩ ⟨hu.trans hv,hs⟩ hv
  unfold F at e
  linarith only [e]

theorem area_one (m : ℕ) :
    area m 1 = ((m:ℝ)+2)^2*(7*m+9) /
      (3*(2*(m:ℝ)+3)*(3*m+4)*(3*m+5)) := by
  simp only [area,power,one_pow,mul_one,Nat.cast_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

theorem area_le (m : ℕ) : area m 1 ≤ 7/54 + 1/((m:ℝ)+2) := by
  have h : 0 ≤ (8352:ℝ)+17088*m+11613*(m:ℝ)^2+2619*(m:ℝ)^3 := by positivity
  rw [area_one,div_add_div _ _ (by norm_num : (54:ℝ) ≠ 0)
    (by positivity : (m:ℝ)+2 ≠ 0),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

end
end Prophet58.Bulk
