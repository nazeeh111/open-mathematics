import SpatialDeriv

/-!
The spatial score and diagonal Hessian of information content. The
conditional means and variances appearing on the right are the actual
conditional moments from the density comparison.
-/

open MeasureTheory

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

def coordinateVariance (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : Fin n → ℝ) (i : Fin n) :=
  ∫ x in coordinates K, posteriorDensity K t y x * (x i - posteriorMean K t y i)^2

theorem sum_coordinateVariance (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    ∑ i, coordinateVariance K t y i = posteriorVariance K t y := by
  unfold coordinateVariance posteriorVariance moment distanceSq
  simp_rw [Finset.mul_sum]
  symm
  apply integral_finset_sum
  intro i _
  have hp : Continuous (posteriorDensity K t y) := (weight_continuous t y).div_const _
  exact (hp.mul (((continuous_apply i).sub continuous_const).pow 2)).continuousOn.integrableOn_compact
    (coordinates_compact h)

theorem weighted_mean (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (∫ x in coordinates K, weight t y x * x i) / normalizer K t y =
      posteriorMean K t y i := by
  unfold posteriorMean posteriorDensity
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]

theorem centered_first (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (∫ x in coordinates K, posteriorDensity K t y x * (x i - posteriorMean K t y i)) = 0 := by
  have hp : Continuous (posteriorDensity K t y) := (weight_continuous t y).div_const _
  simp_rw [mul_sub]
  rw [integral_sub ((hp.mul (continuous_apply i)).continuousOn.integrableOn_compact
        (coordinates_compact h))
      ((hp.mul continuous_const).continuousOn.integrableOn_compact (coordinates_compact h)),
    integral_mul_const, posterior_unit h, one_mul]
  exact sub_self _

theorem normalizer_slide_deriv (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n)
    (s : ℝ) :
    HasDerivAt (fun r => normalizer K t (slide y i r))
      (normalizer K t (slide y i s) *
        ((posteriorMean K t (slide y i s) i - slide y i s i)/t)) s := by
  have a := weighted_slide_deriv h t y i (f := fun _ => 1) continuous_const s
  simp only [mul_one] at a
  let z := slide y i s
  have hp := weight_continuous t z
  have e : (∫ x in coordinates K, weight t z x * ((x i - z i) / t)) =
      normalizer K t z * ((posteriorMean K t z i - z i) / t) := by
    simp_rw [← mul_div_assoc, integral_div, mul_sub]
    rw [integral_sub ((hp.mul (continuous_apply i)).continuousOn.integrableOn_compact
          (coordinates_compact h))
        ((hp.mul continuous_const).continuousOn.integrableOn_compact (coordinates_compact h)),
      integral_mul_const, ← weighted_mean]
    have hn := (normalizer_pos h t z).ne'
    change ((_ - normalizer K t z * z i) / t) = _
    rw [mul_div_cancel₀ _ hn]
  rw [show normalizer K t (slide y i s) *
        ((posteriorMean K t (slide y i s) i - slide y i s i)/t) = _ from e.symm]
  exact a

theorem information_deriv (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n)
    (s : ℝ) :
    HasDerivAt (fun u => information K t (slide y i u))
      ((slide y i s i - posteriorMean K t (slide y i s) i)/t) s := by
  simp only [information_eq h]
  have a := (normalizer_slide_deriv h t y i s).log (normalizer_pos h t _).ne'
  convert a.const_sub (-(n * Real.log (amplitude t))) using 1
  rw [mul_div_cancel_left₀ _ (normalizer_pos h t _).ne']
  ring

theorem mean_slide_deriv (h : IsIntegerTile K) (t : ℝ)
    (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun r => posteriorMean K t (slide y i r) i)
      (coordinateVariance K t (slide y i s) i / t) s := by
  let z := slide y i s
  let m := posteriorMean K t z i
  let D := normalizer K t z
  let c := fun x : Fin n → ℝ => x i - m
  have hc : Continuous c := (continuous_apply i).sub continuous_const
  have centered (u : Fin n → ℝ) :
      (∫ x in coordinates K, weight t u x * c x) =
        normalizer K t u * (posteriorMean K t u i - m) := by
    have hw := weight_continuous t u
    simp only [c, mul_sub]
    rw [integral_sub ((hw.mul (continuous_apply i)).continuousOn.integrableOn_compact
          (coordinates_compact h))
        ((hw.mul continuous_const).continuousOn.integrableOn_compact (coordinates_compact h)),
      integral_mul_const, ← weighted_mean,
      mul_div_cancel₀ _ (normalizer_pos h t u).ne']
    rfl
  have num : (∫ x in coordinates K, weight t z x * ((x i - z i) / t) * c x) =
      D * (coordinateVariance K t z i / t) := by
    let p := posteriorDensity K t z
    have hp : Continuous p := (weight_continuous _ _).div_const _
    have hn : D ≠ 0 := (normalizer_pos h _ _).ne'
    have e (x : Fin n → ℝ) :
        weight t z x * ((x i - z i) / t) * c x =
          D * ((p x * (c x)^2 + (p x * c x) * (m - z i)) / t) := by
      have e1 : weight t z x = D * p x := (mul_div_cancel₀ _ hn).symm
      rw [e1]
      unfold c
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_div,
      integral_add ((hp.mul (hc.pow 2)).continuousOn.integrableOn_compact (coordinates_compact h))
        (((hp.mul hc).mul continuous_const).continuousOn.integrableOn_compact (coordinates_compact h)),
      integral_mul_const]
    have zero : (∫ x in coordinates K, p x * c x) = 0 := centered_first h t z i
    rw [zero, zero_mul, add_zero]
    rfl
  have den := normalizer_slide_deriv h t y i s
  have dv := (weighted_slide_deriv h t y i hc s).div den (normalizer_pos h _ _).ne'
  have val (r : ℝ) :
      (∫ x in coordinates K, weight t (slide y i r) x * c x) / normalizer K t (slide y i r) =
        posteriorMean K t (slide y i r) i - m := by
    rw [centered, mul_div_cancel_left₀ _ (normalizer_pos h _ _).ne']
  have same : (fun r => (∫ x in coordinates K, weight t (slide y i r) x * c x) /
        normalizer K t (slide y i r)) = (fun r => posteriorMean K t (slide y i r) i - m) :=
    funext val
  rw [same, num, centered] at dv
  convert dv.add_const m using 1
  · funext r
    simp
  · change coordinateVariance K t z i / t =
      (D * (coordinateVariance K t z i / t) * D -
        D * (m - m) * _) / D^2
    have hn : D ≠ 0 := (normalizer_pos h _ _).ne'
    rw [sub_self, mul_zero, zero_mul, sub_zero]
    apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
    ring

/-- Squared Euclidean norm of the vector of partial derivatives. -/
def gradientSquare (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :=
  ∑ i, (deriv (fun s => f (slide y i s)) 0)^2

/-- Sum of second directional derivatives along the coordinate axes. -/
def laplace (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :=
  ∑ i, deriv (deriv (fun s => f (slide y i s))) 0

theorem score_norm (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    gradientSquare (information K t) y =
      distanceSq y (posteriorMean K t y) / t^2 := by
  unfold gradientSquare distanceSq
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [(information_deriv h t y i 0).deriv, slide_zero, div_pow]
  ring

theorem second_derivative (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ)
    (i : Fin n) :
    deriv (deriv (fun s => information K t (slide y i s))) 0 =
      1/t - coordinateVariance K t y i / t^2 := by
  have e : deriv (fun s => information K t (slide y i s)) =
      (fun s => (y i + s - posteriorMean K t (slide y i s) i)/t) := by
    funext s
    rw [(information_deriv h t y i s).deriv, slide_coord]
  rw [e, ((((hasDerivAt_id' (0 : ℝ)).const_add (y i)).sub
    (mean_slide_deriv h t y i 0)).div_const t).deriv, slide_zero]
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem laplace_information (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    laplace (information K t) y = n/t - posteriorVariance K t y / t^2 := by
  unfold laplace
  simp_rw [second_derivative h t y]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_coordinateVariance h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The pointwise posterior estimate with the genuine partial derivatives
of the logarithm of the smoothed indicator. -/
theorem differential_penalty (h : IsIntegerTile K) {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (y : Fin n → ℝ) :
    t / 2 * gradientSquare (information K t) y +
      t^2 / (2*v) * laplace (information K t) y ≤
      information K t y + n * (t / (2*v) - Real.log (1 + t/v) / 2 - loss v (v/t)) := by
  rw [score_norm h, laplace_information h]
  exact pointwise_penalty h ht hv y

#print axioms information_deriv
#print axioms mean_slide_deriv
#print axioms differential_penalty

end

end IntegerLatticeTiles
