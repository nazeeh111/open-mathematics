import Prophet58.SkewCoefficients
import Prophet58.SkewLeading
import Prophet58.SkewCombine

/-! The normal-density terms of order four, in standardized units. -/
namespace Prophet58.Skew
noncomputable section
open Set Bulk.Normal
variable {c p g a r : ℝ}

def residue (p c g r a t : ℝ) :=
  g^2*remBound p c g -
    (c*p*g*(1-g))/6*(signed c g*(h2 t*height t)) -
    c*g^2/12*(r*signed c g*(p*yCoef p g-c*zCoef p g)*(h3 t*height t)) +
    p*g/36*(sCoef p c g*a*(h4 t*height t)) -
    c*g^3*p/36*(r^2*signed c g*jCoef p c g*(h4 t*height t))

theorem abs_mult {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem h2_bound (t : ℝ) : |h2 t*height t| ≤ 2/5 := by
  rw [abs_mul,abs_of_pos (height_pos t)]
  exact Heat.second_bound t

theorem h3_bound (t : ℝ) : |h3 t*height t| ≤ 56/100 := by
  rw [abs_mul,abs_of_pos (height_pos t)]
  exact third_bound t

theorem h4_bound (t : ℝ) : |h4 t*height t| ≤ 6/5 := by
  rw [abs_mul,abs_of_pos (height_pos t)]
  exact fourth t

set_option maxHeartbeats 1600000 in
theorem residue_le (hp : p ∈ Icc (0:ℝ) 1) (hc : 0 < c) (hu : c ≤ 1)
    (hg : g ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1)
    (hr : 0 ≤ r) (hw : r ≤ 4/7) (t : ℝ) :
    residue p c g r a t ≤ charge p c g (max p c) := by
  have hs := signed_bound hc hu hg
  have p₀ := hp.1
  have g₀ := hg.1
  have g₁ := sub_nonneg.mpr hg.2
  have u : |r| ≤ 4/7 := by rwa [abs_of_nonneg hr]
  have v : |r^2| ≤ (4/7)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) u 2
  have q₁ := abs_mult hs (h2_bound t)
  have q₂ := abs_mult (abs_mult (abs_mult u hs) (bound_mix hp hg c)) (h3_bound t)
  have q₃ := abs_mult (abs_mult (bound_s p hc.le hg.2) ha) (h4_bound t)
  have q₄ := abs_mult (abs_mult (abs_mult v hs) (bound_j hp hc.le hg)) (h4_bound t)
  have a₁ := mul_le_mul_of_nonneg_left (abs_le.mp q₁).1
    (by positivity : 0 ≤ c*p*g*(1-g)/6)
  have a₂ := mul_le_mul_of_nonneg_left (abs_le.mp q₂).1
    (by positivity : 0 ≤ c*g^2/12)
  have a₃ := mul_le_mul_of_nonneg_left (abs_le.mp q₃).2
    (by positivity : 0 ≤ p*g/36)
  have a₄ := mul_le_mul_of_nonneg_left (abs_le.mp q₄).1
    (by positivity : 0 ≤ c*g^3*p/36)
  unfold residue remBound charge
  linarith only [a₁,a₂,a₃,a₄]

theorem bill_normal (hp : 0 < p) (hq : p ≤ 1) (hc : 0 < c) (hu : c ≤ 1)
    (hg : g ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1)
    (hr : 0 ≤ r) (hw : r ≤ 4/7) (t : ℝ) :
    (p-c)*leading (tCoef p c g) r a t + r^2*residue p c g r a t ≤
      c*r^2*gain c + 294/1000*max 0 (p-c) := by
  have d := leading_bounds ⟨hp.le,hq⟩ (bound_t hp.le hc hu hg) ha hr hw t
  have q := residue_le ⟨hp.le,hq⟩ hc hu hg ha hr hw t
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (sq_nonneg r))).trans
    (excess hp hq hc hu hg hr hw d.1 d.2)

end
end Prophet58.Skew
