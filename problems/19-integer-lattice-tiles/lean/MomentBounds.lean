import HeatMass
import VarianceDeriv

/-!
A common integrable bound for local variance derivatives. Replace the
variance by four times its value in the kernel. The wider Gaussian
absorbs the quadratic distance factor from differentiation.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t s : ℝ}

theorem posterior_pos (h : IsIntegerTile K) (t : ℝ) (y x : Fin n → ℝ) :
    0 < posteriorDensity K t y x := div_pos (weight_pos t y x) (normalizer_pos h t y)

theorem distance_nonneg (y x : Fin n → ℝ) : 0 ≤ distanceSq y x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem moment_nonneg (h : IsIntegerTile K) (t : ℝ) (y z : Fin n → ℝ) :
    0 ≤ moment K t y z :=
  integral_nonneg fun _ => mul_nonneg (posterior_pos h _ _ _).le (distance_nonneg _ _)

theorem variance_nonneg (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 ≤ coordinateVariance K t y i :=
  integral_nonneg fun _ => mul_nonneg (posterior_pos h _ _ _).le (sq_nonneg _)

theorem variance_le_moment (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    coordinateVariance K t y i ≤ moment K t y y := by
  rw [moment_around_mean h t y y, ← sum_coordinateVariance h]
  exact le_trans (Finset.single_le_sum (fun j _ => variance_nonneg h t y j)
    (Finset.mem_univ i)) (le_add_of_nonneg_right (distance_nonneg _ _))

theorem sq_deviation_le (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (y i - posteriorMean K t y i)^2 ≤ moment K t y y := by
  rw [moment_around_mean h t y y, show (y i - posteriorMean K t y i)^2 =
      (posteriorMean K t y i - y i)^2 by ring]
  apply le_trans _ (le_add_of_nonneg_left (moment_nonneg h _ _ _))
  exact Finset.single_le_sum (f := fun j => (posteriorMean K t y j - y j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem absorb {x : ℝ} (hx : 0 ≤ x)
    (ht : 0 < t) (hs : 0 < s) (hu : s ≤ 2*t) :
    Real.exp (-x / (2*s)) * (1 + x) ≤ (1 + 8*t) * Real.exp (-x / (2*(4*t))) := by
  have hu' : x/(4*t) ≤ x/(2*s) :=
    div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  have a := Real.exp_le_exp.mpr
    (show -x/(2*s) ≤ -x/(8*t) + -x/(8*t) by
      rw [neg_div,neg_div,show -(x/(8*t)) + -(x/(8*t)) = -(x/(4*t)) by ring]
      exact neg_le_neg hu')
  have b : Real.exp (-x/(8*t)) * (1+x) ≤ 1 + 8*t := by
    rw [neg_div,Real.exp_neg]
    apply (inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    have ex := Real.add_one_le_exp (x/(8*t))
    have mul := mul_le_mul_of_nonneg_right ex (show 0 ≤ 8*t by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity),one_mul] at mul
    have en : 0 ≤ x/(8*t) := by positivity
    linarith only [mul,ex,en,ht]
  rw [Real.exp_add] at a
  calc
    _ ≤ (Real.exp (-x/(8*t)) * Real.exp (-x/(8*t))) * (1+x) :=
      mul_le_mul_of_nonneg_right a (by positivity)
    _ = (Real.exp (-x/(8*t)) * (1+x)) * Real.exp (-x/(8*t)) := by ring
    _ ≤ _ := by
      rw [show 2*(4*t) = 8*t by ring]
      exact mul_le_mul_of_nonneg_right b (Real.exp_pos _).le

def majorant (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Fin n → ℝ) :=
  amplitude (t/2) ^ n * ((1+8*t) * normalizer K (4*t) y)

theorem majorant_integrable (h : IsIntegerTile K) (ht : 0 < t) :
    Integrable (majorant K t) := by
  have hi := heat_integrable h (by positivity : 0 < 4*t)
  have e : (fun y => normalizer K (4*t) y) =
      fun y => heatDensity K (4*t) y / amplitude (4*t)^n := by
    funext y
    rw [heatDensity, mul_div_cancel_left₀ _ (pow_pos (amplitude_pos _) _).ne']
  have iz : Integrable (fun y => normalizer K (4*t) y) := by
    rw [e]
    exact hi.div_const _
  exact (iz.const_mul (1+8*t)).const_mul _

theorem heat_moment_bound (h : IsIntegerTile K)
    (ht : 0 < t) (hs : t/2 ≤ s) (hu : s ≤ 2*t) (y : Fin n → ℝ) :
    heatDensity K s y * (1 + moment K s y y) ≤ majorant K t y := by
  have hs' : 0 < s := lt_of_lt_of_le (half_pos ht) hs
  have ac : amplitude s ≤ amplitude (t/2) := by
    have a : 2*Real.pi*(t/2) ≤ 2*Real.pi*s := mul_le_mul_of_nonneg_left hs (by positivity)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (by positivity) a)) (by norm_num))
  have hsK := coordinates_compact h
  have ig : IntegrableOn (weight s y) (coordinates K) volume := (weight_continuous s y).continuousOn.integrableOn_compact hsK
  have idist : IntegrableOn (fun x => weight s y x * distanceSq y x) (coordinates K) volume := ((weight_continuous s y).mul (distanceSq_continuous y)).continuousOn.integrableOn_compact hsK
  have il : IntegrableOn (fun x => weight s y x * (1 + distanceSq y x)) (coordinates K) volume :=
    ((weight_continuous s y).mul
    (continuous_const.add (distanceSq_continuous y))).continuousOn.integrableOn_compact hsK
  have ir : IntegrableOn (fun x => (1+8*t) * weight (4*t) y x) (coordinates K) volume :=
    (continuous_const.mul (weight_continuous (4*t) y)).continuousOn.integrableOn_compact hsK
  have le : (∫ x in coordinates K, weight s y x * (1 + distanceSq y x)) ≤
      ∫ x in coordinates K, (1+8*t) * weight (4*t) y x :=
    integral_mono il ir (fun x => absorb (distance_nonneg y x) ht hs' hu)
  simp_rw [mul_add, mul_one] at le
  rw [integral_add ig idist, weighted_moment h, integral_const_mul] at le
  have e : normalizer K s y * (1 + moment K s y y) ≤
      (1+8*t) * normalizer K (4*t) y := by
    rw [mul_add, mul_one]
    exact le
  rw [heatDensity, mul_assoc, majorant]
  exact mul_le_mul (pow_le_pow_left₀ (amplitude_pos s).le ac n) e
    (mul_nonneg (normalizer_pos h _ _).le (add_nonneg zero_le_one (moment_nonneg h _ _ _)))
    (pow_pos (amplitude_pos _) _).le

#print axioms heat_moment_bound

end

end IntegerLatticeTiles
