import Prophet58.HeatOrder
import Prophet58.HeatRange

/-! A variance step of size at most 1/2500. The intermediate
standard deviations remain at least 93 percent of the initial one. -/
namespace Prophet58.Heat
noncomputable section
open Real Set
variable {v w l t : ℝ}

theorem inner (hv : 1/324 ≤ v) (hl : 0 ≤ l) (hu : l ≤ 1/2500)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 < v-t*l ∧ 93/100*√v ≤ √(v-t*l) := by
  have f := mul_le_of_le_one_left hl ht.2
  have p : 0 < v-t*l := by linarith only [hv,hu,f]
  refine ⟨p,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,sq_sqrt (by linarith only [hv]),sq_sqrt p.le]
  linarith only [hv,hu,f]

theorem recent (hv : 1/324 ≤ v) (hl : 0 ≤ l) (hu : l ≤ 1/2500)
    (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    bend (√(v-t*l)) x ≤ 5/4*(2/5/(√v)^3) := by
  have r := inner hv hl hu ht
  refine ((le_abs_self _).trans (bend_bound (sqrt_pos.mpr r.1) x)).trans ?_
  have p : 0 < v := by linarith only [hv]
  have pr := sqrt_pos.mpr r.1
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have d := pow_le_pow_left₀ (by positivity) r.2 3
  linarith only [d,show (0:ℝ) ≤ (√v)^3 by positivity]

theorem call_inc (hw : 0 < w) (hv : w ≤ v) (x : ℝ) :
    call (√w) x ≤ call (√v) x := by
  have f : MonotoneOn (fun t => call (√t) x) (Icc w v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (call_v (hw.trans_le ht.1) x).continuousAt.continuousWithinAt
    · exact fun t ht => (call_v (hw.trans_le (interior_subset ht).1) x).differentiableAt.differentiableWithinAt
    intro t ht
    have p := hw.trans_le (interior_subset ht).1
    rw [(call_v p x).deriv]
    exact div_nonneg (phi_nn (sqrt_pos.mpr p) _) (by norm_num)
  exact f (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv

theorem temporal (hv : 1/324 ≤ v) (hl : 0 ≤ l) (hu : l ≤ 1/2500) (x : ℝ) :
    call (√(v-l)) x ≤ call (√v) x-l/2*phi (√v) x+
      (2/5/(√v)^3)*(5*l^2/32) := by
  let z := fun t : ℝ => v-t*l
  let f := fun t => call (√(z t)) x
  let g := fun t => phi (√(z t)) x/2*(-l)
  let j := fun t => bend (√(z t)) x/2*(-l)/2*(-l)
  have dz (t : ℝ) : HasDerivAt z (-l) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const l).const_sub v
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < z t := (inner hv hl hu ht).1
  have a : Heat.deriv f g :=
    fun t ht => (call_v (pos t ht) x).comp t (dz t)
  have b : Heat.deriv g j :=
    fun t ht => (((phi_v (pos t ht) x).comp t (dz t)).div_const 2).mul_const (-l)
  have u (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : j t ≤ (2/5/(√v)^3)*(5*l^2/16) := by
    unfold j z
    linarith only [mul_le_mul_of_nonneg_right (recent hv hl hu ht x) (sq_nonneg l)]
  have d := upper2 a b u
  simp only [f,g,z,zero_mul,one_mul,sub_zero] at d
  linarith only [d]

end
end Prophet58.Heat
