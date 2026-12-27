import Posterior

/-!
Posterior mean and variance, followed by the pointwise entropy inequality
in moment form. The quantities on the left are defined by integrals, so
the estimate itself requires no heat-flow regularity hypothesis.
-/

open MeasureTheory

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

def posteriorMean (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : Fin n → ℝ) (i : Fin n) :=
  ∫ x in coordinates K, posteriorDensity K t y x * x i

def posteriorVariance (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : Fin n → ℝ) := moment K t y (posteriorMean K t y)

theorem moment_around_mean (h : IsIntegerTile K) (t : ℝ) (y z : Fin n → ℝ) :
    moment K t y z =
      posteriorVariance K t y + distanceSq z (posteriorMean K t y) := by
  let p := posteriorDensity K t y
  let m := posteriorMean K t y
  let S := coordinates K
  have hp : Continuous p := (weight_continuous t y).div_const _
  have hs : IsCompact S := coordinates_compact h
  have h1 : (∫ x in S, p x) = 1 := posterior_unit h t y
  have split_moment (a : Fin n → ℝ) :
      moment K t y a = ∑ i, ∫ x in S, p x * (x i - a i)^2 := by
    unfold moment distanceSq
    simp_rw [Finset.mul_sum]
    apply integral_finset_sum
    intro i _
    have hi : Continuous (fun x : Fin n → ℝ => p x * (x i - a i)^2) :=
      hp.mul (((continuous_apply i).sub continuous_const).pow 2)
    exact hi.continuousOn.integrableOn_compact hs
  change moment K t y z = moment K t y m + ∑ i, (m i - z i)^2
  rw [split_moment, split_moment, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hmean : (∫ x in S, p x * (x i - m i)) = 0 := by
    have h₁ : IntegrableOn (fun x => p x * x i) S volume :=
      (hp.mul (continuous_apply i)).continuousOn.integrableOn_compact hs
    have h₂ : IntegrableOn (fun x => p x * m i) S volume :=
      (hp.mul continuous_const).continuousOn.integrableOn_compact hs
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂, integral_mul_const, h1, one_mul]
    exact sub_self (m i)
  have hg : IntegrableOn (fun x => p x * (x i - m i)^2) S volume :=
    (hp.mul (((continuous_apply i).sub continuous_const).pow 2)).continuousOn.integrableOn_compact hs
  have hb : IntegrableOn (fun x => (2 * (m i - z i)) * (p x * (x i - m i))) S volume :=
    (continuous_const.mul
      (hp.mul ((continuous_apply i).sub continuous_const))).continuousOn.integrableOn_compact hs
  have hd : IntegrableOn (fun x => p x * (m i - z i)^2) S volume :=
    (hp.mul continuous_const).continuousOn.integrableOn_compact hs
  have hab : IntegrableOn (fun x => p x * (x i - m i)^2 +
      2 * (m i - z i) * (p x * (x i - m i))) S volume := hg.add hb
  calc
    (∫ x in S, p x * (x i - z i)^2) = ∫ x in S,
        p x * (x i - m i)^2 + 2 * (m i - z i) * (p x * (x i - m i)) +
          p x * (m i - z i)^2 := by
      apply setIntegral_congr_fun hs.measurableSet
      intro x _
      ring
    _ = _ := by
      rw [integral_add hab hd, integral_add hg hb, integral_mul_const ((m i - z i)^2),
        integral_const_mul (2 * (m i - z i)), hmean, h1]
      ring

/-- The Gaussian amplitude per coordinate and the information content of
the tile convolved with the Gaussian of variance t. -/
def amplitude (t : ℝ) := Real.exp (-(Real.log (2 * Real.pi * t)) / 2)

def heatDensity (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Fin n → ℝ) :=
  amplitude t ^ n * normalizer K t y

def information (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Fin n → ℝ) :=
  -Real.log (heatDensity K t y)

def loss (v r : ℝ) := -Real.log (intervalMass (v / (1 + r)) (amplitude (v / (1 + r))))

theorem amplitude_pos (t : ℝ) : 0 < amplitude t := Real.exp_pos _

theorem heatDensity_pos (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    0 < heatDensity K t y :=
  mul_pos (pow_pos (amplitude_pos _) _) (normalizer_pos h t y)

theorem information_eq (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    information K t y = -(n * Real.log (amplitude t)) - Real.log (normalizer K t y) := by
  rw [information, heatDensity,
    Real.log_mul (pow_pos (amplitude_pos _) _).ne' (normalizer_pos h _ _).ne', Real.log_pow]
  ring

private theorem amplitude_relation {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Real.log (amplitude (v / (1 + v / t))) =
      Real.log (amplitude t) + Real.log (1 + t / v) / 2 := by
  have hr : 0 < 1 + t / v := by positivity
  have hr' : 0 < 2 * Real.pi * t := by positivity
  have e : 2 * Real.pi * (v / (1 + v / t)) = 2 * Real.pi * t / (1 + t / v) := by
    field_simp
    ring
  rw [amplitude, amplitude, Real.log_exp, Real.log_exp, e, Real.log_div hr'.ne' hr.ne']
  ring

private theorem posterior_algebra {t v d R V L q a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (p : L + (V + R) / (2 * t) ≤ -(d * (a + Real.log (1 + t / v) / 2)) +
      V / (2 * (v / (1 + v / t))) + d * q) :
    t / 2 * (R / t^2) + t^2 / (2 * v) * (d / t - V / t^2) ≤
      - (d * a) - L + d * (t / (2 * v) - Real.log (1 + t / v) / 2 - -q) := by
  have e : V / (2 * (v / (1 + v / t))) = V / (2 * t) + V / (2 * v) := by
    field_simp
    ring
  have e' : t / 2 * (R / t^2) + t^2 / (2 * v) * (d / t - V / t^2) =
      R / (2 * t) + d * (t / (2 * v)) - V / (2 * v) := by
    field_simp
    ring
  rw [e, add_div] at p
  rw [e']
  linarith only [p]

/-- Equation (4) of the paper in terms of the two conditional moments.
The identification with spatial derivatives is a separate analytic step. -/
theorem pointwise_penalty (h : IsIntegerTile K) {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (y : Fin n → ℝ) :
    t / 2 * (distanceSq y (posteriorMean K t y) / t^2) +
      t^2 / (2 * v) * (n / t - posteriorVariance K t y / t^2) ≤
    information K t y + n * (t / (2 * v) - Real.log (1 + t / v) / 2 - loss v (v / t)) := by
  have hβ : 0 < v / (1 + v / t) := by positivity
  have p := posterior_comparison h ht hβ (amplitude_pos (v / (1 + v / t)))
    y (posteriorMean K t y)
  rw [moment_around_mean h t y y, amplitude_relation ht hv] at p
  rw [information_eq h, loss]
  exact posterior_algebra ht hv p

#print axioms moment_around_mean
#print axioms pointwise_penalty

end

end IntegerLatticeTiles
