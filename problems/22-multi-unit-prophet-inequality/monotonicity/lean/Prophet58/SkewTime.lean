import Prophet58.SkewTaper
import Prophet58.SkewRange

/-! Time step with the perturbation fixed at its final coefficient. -/
namespace Prophet58.Skew
noncomputable section
open Real Set

variable {v l b : ℝ}

theorem change_radius (hl : 0 ≤ l)
    (hb : |b| ≤ (√(v-l))^3/27) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |b| ≤ (√(v-t*l))^3/27 := by
  have e := mul_le_of_le_one_left hl ht.2
  exact hb.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (sqrt_le_sqrt (by linarith only [e])) 3)
    (by norm_num))

theorem temporal (hl : 0 ≤ l) (hu : l ≤ (1/25)^2) (h : floorV ≤ v-l)
    (hb : |b| ≤ (√(v-l))^3/27) (x : ℝ) :
    potential (√(v-l)) b x ≤ potential (√v) b x-l/2*second (√v) b x+
      3/5*(22/100/(√v)^3*(l^2/4)) := by
  let z := fun t : ℝ => v-t*l
  let f := fun t => potential (√(z t)) b x
  let g := fun t => second (√(z t)) b x/2*(-l)
  let j := fun t => fourthD (√(z t)) b x/2*(-l)/2*(-l)
  have dz (t : ℝ) : HasDerivAt z (-l) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const l).const_sub v
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < z t := (inward hl hu h ht).1
  have a : Heat.deriv f g :=
    fun t ht => (potential_v (pos t ht) b x).comp t (dz t)
  have d : Heat.deriv g j :=
    fun t ht => (((second_v (pos t ht) b x).comp t (dz t)).div_const 2).mul_const (-l)
  have u (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      j t ≤ (1+3/5*t)*(22/100/(√v)^3*(l^2/4)) := by
    have p : 0 < v := by linarith only [hl,(segment hu h).1]
    have q := pos t ht
    have e : 22/100/(√(z t))^3 ≤ (1+3/5*t)*(22/100/(√v)^3) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      change (22:ℝ)/100*(√v)^3 ≤ (1+3/5*t)*(22/100)*(√(v-t*l))^3
      linarith only [(inward hl hu h ht).2]
    have r := (fourth_bound (sqrt_pos.mpr q) (change_radius hl hb ht) x).2.trans e
    unfold j
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg l)]
  have w := upper_line a d u
  simp only [f,g,z,zero_mul,one_mul,sub_zero] at w
  linarith only [w]

end
end Prophet58.Skew
