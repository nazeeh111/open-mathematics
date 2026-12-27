import Continuity
import MomentBounds

/-!
Integrable spatial products for the tilted density. The same tilted
second moment controls each coordinate score, its square, and the
corresponding diagonal entry of the Hessian.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {l t : ℝ}

def score (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (i : Fin n) (y : Fin n → ℝ) :=
  (y i - posteriorMean K t y i)/t

def diagonal (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (i : Fin n) (y : Fin n → ℝ) :=
  1/t - coordinateVariance K t y i/t^2

theorem score_continuous (h : IsIntegerTile K) (t : ℝ) (i : Fin n) :
    Continuous (score K t i) :=
  ((continuous_apply i).sub (continuous_mean h t i)).div_const _

theorem diagonal_continuous (h : IsIntegerTile K) (t : ℝ) (i : Fin n) :
    Continuous (diagonal K t i) :=
  continuous_const.sub ((continuous_variance h t i).div_const _)

private theorem tilted_product (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t)
    {f : (Fin n → ℝ) → ℝ} (cf : Continuous f) (hf : ∀ y, |f y| ≤ 1 + moment K t y y) :
    Integrable (fun y => tilt K l t y * f y) := by
  apply (majorant_integrable h ht).mono' (((continuous_tilt h l t).mul cf).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (tilt_pos h l t y)]
  apply le_trans _ (heat_moment_bound h ht (le_of_lt (half_lt_self ht)) (by linarith) y)
  exact mul_le_mul (tilt_le h hl ht y) (hf y) (abs_nonneg _) (heatDensity_pos h _ _).le

theorem score_integrable (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (i : Fin n) :
    Integrable (fun y => tilt K l t y * score K t i y) := by
  have hi := tilted_product h hl ht ((continuous_apply i).sub (continuous_mean h t i))
    (by
      intro y
      have a := sq_deviation_le h t y i
      have b := sq_nonneg (|y i - posteriorMean K t y i| - 1)
      change |y i - posteriorMean K t y i| ≤ _
      nlinarith only [a,b,sq_abs (y i - posteriorMean K t y i),abs_nonneg (y i - posteriorMean K t y i)])
  simp only [score,← mul_div_assoc]
  exact hi.div_const _

theorem square_integrable (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (i : Fin n) :
    Integrable (fun y => tilt K l t y * (score K t i y)^2) := by
  have hi := tilted_product h hl ht (((continuous_apply i).sub (continuous_mean h t i)).pow 2)
    (by
      intro y
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_deviation_le h t y i).trans (le_add_of_nonneg_left zero_le_one))
  simp only [score,div_pow,← mul_div_assoc]
  exact hi.div_const _

theorem diagonal_integrable (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (i : Fin n) :
    Integrable (fun y => tilt K l t y * diagonal K t i y) := by
  have hi := tilted_product h hl ht (continuous_variance h t i)
    (by
      intro y
      rw [abs_of_nonneg (variance_nonneg h _ _ _)]
      exact (variance_le_moment h t y i).trans (le_add_of_nonneg_left zero_le_one))
  simp only [diagonal,mul_sub,← mul_div_assoc,mul_one]
  exact ((tilt_integrable h hl ht).div_const _).sub (hi.div_const _)

theorem weighted_gradient (h : IsIntegerTile K) (l t : ℝ) (y : Fin n → ℝ) :
    tilt K l t y * gradientSquare (information K t) y =
      ∑ i, tilt K l t y * (score K t i y)^2 := by
  rw [gradientSquare,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(information_deriv h t y i 0).deriv,slide_zero]
  rfl

theorem weighted_laplace (h : IsIntegerTile K) (l t : ℝ) (y : Fin n → ℝ) :
    tilt K l t y * laplace (information K t) y =
      ∑ i, tilt K l t y * diagonal K t i y := by
  rw [laplace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [second_derivative h]
  rfl

theorem gradient_integrable (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    Integrable (fun y => tilt K l t y * gradientSquare (information K t) y) := by
  simp_rw [weighted_gradient h]
  exact integrable_finset_sum _ (fun i _ => square_integrable h hl ht i)

theorem laplace_integrable (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    Integrable (fun y => tilt K l t y * laplace (information K t) y) := by
  simp_rw [weighted_laplace h]
  exact integrable_finset_sum _ (fun i _ => diagonal_integrable h hl ht i)

#print axioms gradient_integrable
#print axioms laplace_integrable

end

end IntegerLatticeTiles
