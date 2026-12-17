import Prophet58.TrioMass

/-! For Beta(4,m+1), exact mass and first two moments on each
subinterval. The measure is multiplied by the horizon m+5. -/
namespace Prophet58.Quart
noncomputable section
open Set MeasureTheory

def density (m : ℕ) (x : ℝ) :=
  ((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3)*((m:ℝ)+4)*((m:ℝ)+5)/6*x^3*(1-x)^m

def area (m : ℕ) (a b : ℝ) (g : ℝ → ℝ) :=
  ∫ x in a..b, density m x*g x

theorem density_cont (m : ℕ) : Continuous (density m) := by unfold density; fun_prop

theorem normalization (m : ℕ) : Beta.norm 3 m = ((m:ℝ)+4)*((m:ℝ)+3)*((m:ℝ)+2)*((m:ℝ)+1)/6 := by
  have h := Beta.left_coeff 2 m
  rw [Trio.normalization] at h
  norm_num at h
  linarith only [h]

theorem measure (m : ℕ) (f : ℝ → ℝ) : Threshold.supply 3 m f = area m 0 1 f := by
  rw [Threshold.supply,normalization,area,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  norm_num [density,Beta.dens]
  ring

theorem area_add (m : ℕ) (a b : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    area m a b (fun x => f x+g x) = area m a b f + area m a b g := by
  simp only [area,mul_add]
  exact intervalIntegral.integral_add (((density_cont m).mul hf).intervalIntegrable _ _)
    (((density_cont m).mul hg).intervalIntegrable _ _)

theorem area_smul (m : ℕ) (a b c : ℝ) (f : ℝ → ℝ) :
    area m a b (fun x => c*f x) = c*area m a b f := by
  rw [area,area,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  ring

theorem area_split (m : ℕ) (a b c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    area m a b f + area m b c f = area m a c f :=
  intervalIntegral.integral_add_adjacent_intervals
    (((density_cont m).mul hf).intervalIntegrable _ _)
    (((density_cont m).mul hf).intervalIntegrable _ _)

theorem area_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, f x ≤ g x) : area m a b f ≤ area m a b g := by
  refine intervalIntegral.integral_mono_on hab
    (((density_cont m).mul hf).intervalIntegrable _ _)
    (((density_cont m).mul hg).intervalIntegrable _ _) ?_
  intro x hx
  have p := ha.trans hx.1
  have q := sub_nonneg.mpr (hx.2.trans hb)
  exact mul_le_mul_of_nonneg_left (h x hx) (by unfold density;positivity)

def mass (m : ℕ) (x : ℝ) :=
  (1-x)^(m+1)*((m:ℝ)+5)*(6+
     6*(m+1:ℝ)*x+
     3*(m+1:ℝ)*(m+2:ℝ)*x^2+
     (m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*x^3)/6
def moment (m : ℕ) (x : ℝ) :=
  (1-x)^(m+1)*(24+
     24*(m+1:ℝ)*x+
     12*(m+1:ℝ)*(m+2:ℝ)*x^2+
     4*(m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*x^3+
     (m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*(m+4:ℝ)*x^4)/6
def squareMass (m : ℕ) (x : ℝ) :=
  (1-x)^(m+1)*(120+
     120*(m+1:ℝ)*x+
     60*(m+1:ℝ)*(m+2:ℝ)*x^2+
     20*(m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*x^3+
     5*(m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*(m+4:ℝ)*x^4+
     (m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*(m+4:ℝ)*(m+5:ℝ)*x^5)/(6*(m+6:ℝ))

theorem mass_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (mass m) (-density m x) x := by
  unfold mass density
  have e₁ := ((hasDerivAt_id' x).const_mul (6*(m+1:ℝ))).const_add 6
  have e₂ := e₁.add ((hasDerivAt_pow 2 x).const_mul (3*(m+1:ℝ)*(m+2:ℝ)))
  have e₃ := e₂.add ((hasDerivAt_pow 3 x).const_mul ((m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)))
  convert (((Pair.common m x).mul_const ((m:ℝ)+5)).mul e₃).div_const 6 using 1
  rw [pow_succ _ m]
  norm_num
  ring

theorem moment_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (moment m) (-(density m x*x)) x := by
  unfold moment density
  have e₁ := ((hasDerivAt_id' x).const_mul (24*(m+1:ℝ))).const_add 24
  have e₂ := e₁.add ((hasDerivAt_pow 2 x).const_mul (12*(m+1:ℝ)*(m+2:ℝ)))
  have e₃ := e₂.add ((hasDerivAt_pow 3 x).const_mul (4*(m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)))
  have e₄ := e₃.add ((hasDerivAt_pow 4 x).const_mul ((m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*(m+4:ℝ)))
  convert ((Pair.common m x).mul e₄).div_const 6 using 1
  rw [pow_succ _ m]
  norm_num
  ring

theorem square_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (squareMass m) (-(density m x*x^2)) x := by
  unfold squareMass density
  have e₁ := ((hasDerivAt_id' x).const_mul (120*(m+1:ℝ))).const_add 120
  have e₂ := e₁.add ((hasDerivAt_pow 2 x).const_mul (60*(m+1:ℝ)*(m+2:ℝ)))
  have e₃ := e₂.add ((hasDerivAt_pow 3 x).const_mul (20*(m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)))
  have e₄ := e₃.add ((hasDerivAt_pow 4 x).const_mul (5*(m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*(m+4:ℝ)))
  have e₅ := e₄.add ((hasDerivAt_pow 5 x).const_mul ((m+1:ℝ)*(m+2:ℝ)*(m+3:ℝ)*(m+4:ℝ)*(m+5:ℝ)))
  convert ((Pair.common m x).mul e₅).div_const (6*(m+6:ℝ)) using 1
  rw [pow_succ _ m]
  norm_num
  field_simp
  ring

theorem primitive (m : ℕ) (a b : ℝ) {f g : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x, HasDerivAt g (-(density m x*f x)) x) :
    area m a b f = g a-g b := by
  rw [area,← neg_neg (∫ x in a..b, density m x*f x),← intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun x _ => hd x)
    ((((density_cont m).mul hf).neg).intervalIntegrable a b)]
  ring

theorem area_mass (m : ℕ) (a b : ℝ) : area m a b (fun _ => 1) = mass m a - mass m b :=
  primitive _ _ _ continuous_const (by simpa using mass_deriv m)

theorem area_moment (m : ℕ) (a b : ℝ) : area m a b id = moment m a - moment m b :=
  primitive _ _ _ continuous_id (moment_deriv m)

theorem area_square (m : ℕ) (a b : ℝ) :
    area m a b (fun x => x^2) = squareMass m a - squareMass m b :=
  primitive _ _ _ (by fun_prop) (square_deriv m)

end
end Prophet58.Quart
