import Prophet58.BoundaryGeomSlope

/-! An exact upper sum from a primitive with integer exponents.
The slope of the chord from zero, multiplied by M, is linear in
the chart variable d for w = M d^(M-1). -/
namespace Prophet58.Geom
noncomputable section
open Set
set_option maxHeartbeats 850000

def angle (m : ℕ) (d : ℝ) := ((m:ℝ)+2)-((m:ℝ)+1)*d

def area (m : ℕ) (d : ℝ) :=
  ((m:ℝ)+2)^2*Bulk.power m 0 d -
  2*((m:ℝ)+2)*((m:ℝ)+1)*Bulk.power m 1 d +
  ((m:ℝ)+1)^2*Bulk.power m 2 d

theorem area_deriv (m : ℕ) (v : ℝ) :
    HasDerivAt (area m) (((m:ℝ)+1)*v^m*(angle m v)^2) v := by
  unfold area
  have a := ((Bulk.power_deriv m 0 v).const_mul (((m:ℝ)+2)^2)).sub
    ((Bulk.power_deriv m 1 v).const_mul (2*((m:ℝ)+2)*((m:ℝ)+1)))
  convert a.add ((Bulk.power_deriv m 2 v).const_mul (((m:ℝ)+1)^2)) using 1
  unfold angle
  ring

theorem change (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hs : v ≤ 1) :
    (v^(m+1)-u^(m+1))*angle m v ^ 2 ≤ area m v-area m u := by
  let F := fun t => area m t-t^(m+1)*angle m v ^ 2
  have d (t : ℝ) : HasDerivAt F
      (((m:ℝ)+1)*t^m*((angle m t)^2-(angle m v)^2)) t := by
    unfold F
    convert (area_deriv m t).sub ((hasDerivAt_pow (m+1) t).mul_const (angle m v ^ 2)) using 1
    rw [show m+1-1=m by omega]
    push_cast
    ring
  have f : MonotoneOn F (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht : t ∈ Icc (0:ℝ) v := interior_subset ht
    have av : 0 ≤ angle m v := by
      unfold angle
      linarith only [mul_le_of_le_one_right (show 0 ≤ (m:ℝ)+1 by positivity) hs]
    have atv : angle m v ≤ angle m t :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 (by positivity)) _
    rw [(d _).deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _))
      (sub_nonneg.mpr (pow_le_pow_left₀ av atv 2))
  have e := f ⟨hu,hv⟩ ⟨hu.trans hv,le_rfl⟩ hv
  unfold F at e
  linarith only [e]

theorem area_zero (m : ℕ) : area m 0 = 0 := by simp [area,Bulk.power]

theorem area_one (m : ℕ) :
    area m 1 = (5*((m:ℝ)+2)-3)/((m:ℝ)+3) := by
  simp only [area,Bulk.power,one_pow,mul_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

theorem slope_angle {m : ℕ} {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (e : x=((m:ℝ)+2)*d^(m+1)) : ((m:ℝ)+2)*slope m x = angle m d := by
  have a : feedback m x = ((m:ℝ)+1)*d^(m+2) := by
    rw [e]; exact feedback_at m hd
  apply mul_right_cancel₀ hx.ne'
  rw [mul_assoc,show slope m x*x=x-feedback m x by exact div_mul_cancel₀ _ hx.ne',a,e,
    pow_succ d (m+1)]
  unfold angle
  ring

end
end Prophet58.Geom
