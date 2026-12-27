import Continuity
import MomentBounds

/-!
Differentiate the tilted mass in the variance parameter. Each variance
has a whole neighbourhood on which the derivatives share the same
integrable majorant.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {l t s : ℝ}

theorem tilt_eq (h : IsIntegerTile K) (l t : ℝ) (y : Fin n → ℝ) :
    tilt K l t y = Real.exp (-(1+l) * information K t y) := by
  rw [tilt,Real.rpow_def_of_pos (heatDensity_pos h _ _), information]
  congr 1
  ring

def dtTilt (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) (y : Fin n → ℝ) :=
  tilt K l t y * (-(1+l) * (n/(2*t) - moment K t y y/(2*t^2)))

theorem tilt_time (h : IsIntegerTile K) (l : ℝ) (ht : 0 < t) (y : Fin n → ℝ) :
    HasDerivAt (fun s => tilt K l s y) (dtTilt K l t y) t := by
  simp only [dtTilt,tilt_eq h]
  exact ((information_time h ht y).const_mul (-(1+l))).exp

theorem dtTilt_continuous (h : IsIntegerTile K) (l t : ℝ) :
    Continuous (dtTilt K l t) :=
  (continuous_tilt h l t).mul (continuous_const.mul
    (continuous_const.sub ((continuous_moment h t).div_const _)))

private def coeff (n : ℕ) (t : ℝ) := n/(2*(t/2)) + 1/(2*(t/2)^2)

private theorem info_bound (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (hs : t/2 ≤ s) :
    |(n:ℝ)/(2*s) - m/(2*s^2)| ≤ coeff n t * (1+m) := by
  have hs' := lt_of_lt_of_le (half_pos ht) hs
  have a : (n:ℝ)/(2*s) ≤ n/(2*(t/2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have b : m/(2*s^2) ≤ m/(2*(t/2)^2) :=
    div_le_div_of_nonneg_left hm (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (half_pos ht).le hs _) (by norm_num))
  apply le_trans (abs_sub _ _)
  rw [abs_of_nonneg (show (0:ℝ) ≤ n/(2*s) by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ m/(2*s^2) by positivity)]
  refine le_trans (add_le_add a b) ?_
  unfold coeff
  rw [show m/(2*(t/2)^2) = 1/(2*(t/2)^2) * m by ring]
  have e1 : (0:ℝ) ≤ (n/(2*(t/2))) * m := by positivity
  have e2 : (0:ℝ) ≤ 1/(2*(t/2)^2) := by positivity
  linarith only [e1,e2]

theorem tilt_moment_bound (h : IsIntegerTile K) (hl : 0 < l)
    (ht : 0 < t) (hs : t/2 ≤ s) (hu : s ≤ 2*t) (y : Fin n → ℝ) :
    tilt K l s y * (1 + moment K s y y) ≤ majorant K t y :=
  (mul_le_mul_of_nonneg_right (tilt_le h hl (lt_of_lt_of_le (half_pos ht) hs) y)
    (add_nonneg zero_le_one (moment_nonneg h _ _ _))).trans (heat_moment_bound h ht hs hu y)

private theorem dtTilt_bound (h : IsIntegerTile K) (hl : 0 < l)
    (ht : 0 < t) (hs : t/2 ≤ s) (hu : s ≤ 2*t) (y : Fin n → ℝ) :
    ‖dtTilt K l s y‖ ≤ ((1+l) * coeff n t) * majorant K t y := by
  have hF := tilt_pos h l s y
  have hc : 0 ≤ coeff n t := by unfold coeff; positivity
  rw [Real.norm_eq_abs,dtTilt,abs_mul,abs_of_pos hF,abs_mul,abs_neg,
      abs_of_pos (show 0 < 1+l by positivity)]
  calc
    _ ≤ tilt K l s y * ((1+l) * (coeff n t * (1 + moment K s y y))) := by
      apply mul_le_mul_of_nonneg_left _ hF.le
      exact mul_le_mul_of_nonneg_left (info_bound _ (moment_nonneg h _ _ _) ht hs) (by positivity)
    _ = ((1+l) * coeff n t) * (tilt K l s y * (1 + moment K s y y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tilt_moment_bound h hl ht hs hu y) (by positivity)

theorem mass_time (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    HasDerivAt (mass K l) (∫ y, dtTilt K l t y) t := by
  have ineq (s : ℝ) (hs : s ∈ Metric.ball t (t/2)) : t/2 ≤ s ∧ s ≤ 2*t := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
    constructor <;> linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := tilt K l) (F' := dtTilt K l)
    (bound := fun y => ((1+l) * coeff n t) * majorant K t y) (half_pos ht)
    (Eventually.of_forall fun s => (continuous_tilt h l s).aestronglyMeasurable)
    (tilt_integrable h hl ht) (dtTilt_continuous h l t).aestronglyMeasurable
    (Eventually.of_forall fun y s hs =>
      dtTilt_bound h hl ht (ineq _ hs).1 (ineq _ hs).2 y)
    ((majorant_integrable h ht).const_mul _)
    (Eventually.of_forall fun y s hs => tilt_time h l
      (lt_of_lt_of_le (half_pos ht) (ineq _ hs).1) y)).2

#print axioms mass_time

end

end IntegerLatticeTiles
