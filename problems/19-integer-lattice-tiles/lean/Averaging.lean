import ScoreBounds
import TiltDerivative
import Translation

/-!
Average the log-density identities over all observations. The boundary
term is removed by integrating the derivative of the tilted score over
a unit interval of translations.
-/
open MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {l t : ℝ}

theorem score_partial (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) (i : Fin n)
    (s : ℝ) : HasDerivAt (fun u => score K t i (slide y i u))
      (diagonal K t i (slide y i s)) s := by
  simp only [score,slide_coord,diagonal]
  convert (((hasDerivAt_id' s).const_add (y i)).sub
    (mean_slide_deriv h t y i s)).div_const t using 1
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem tilt_partial (h : IsIntegerTile K) (l t : ℝ) (y : Fin n → ℝ)
    (i : Fin n) (s : ℝ) :
    HasDerivAt (fun u => tilt K l t (slide y i u))
      (tilt K l t (slide y i s) * (-(1+l) * score K t i (slide y i s))) s := by
  simp only [tilt_eq h]
  exact ((information_deriv h t y i s).const_mul (-(1+l))).exp

theorem partial_identity (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (i : Fin n) :
    (∫ y, tilt K l t y * diagonal K t i y) =
      (1+l) * ∫ y, tilt K l t y * (score K t i y)^2 := by
  let f := fun y => tilt K l t y * score K t i y
  let d := fun y => tilt K l t y * diagonal K t i y - (1+l) * (tilt K l t y * (score K t i y)^2)
  have c := continuous_tilt h l t
  have cd : Continuous d :=
    (c.mul (diagonal_continuous h t i)).sub
      (continuous_const.mul (c.mul ((score_continuous h t i).pow 2)))
  have ia := diagonal_integrable h hl ht i
  have ib := (square_integrable h hl ht i).const_mul (1+l)
  have derivs (y : Fin n → ℝ) (s : ℝ) :
      HasDerivAt (fun u => f (slide y i u)) (d (slide y i s)) s := by
    convert (tilt_partial h l t y i s).mul (score_partial h t y i s) using 1
    unfold d
    ring
  have hz := integral_partial_zero i (f := f) (d := d)
    (score_integrable h hl ht i) (ia.sub ib) cd derivs
  unfold d at hz
  rw [integral_sub ia ib,integral_const_mul] at hz
  exact sub_eq_zero.mp hz

def weightedLaplace (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) :=
  ∫ y, tilt K l t y * laplace (information K t) y

def weightedGradient (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) :=
  ∫ y, tilt K l t y * gradientSquare (information K t) y

theorem ibp (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    weightedLaplace K l t = (1+l) * weightedGradient K l t := by
  unfold weightedLaplace weightedGradient
  simp_rw [weighted_laplace h, weighted_gradient h]
  rw [integral_finset_sum _ (fun i _ => diagonal_integrable h hl ht i),
      integral_finset_sum _ (fun i _ => square_integrable h hl ht i),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => partial_identity h hl ht i)

theorem weightedLaplace_upper (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    weightedLaplace K l t ≤ (n/t) * mass K l t := by
  rw [weightedLaplace,mass,← integral_const_mul]
  apply integral_mono (laplace_integrable h hl ht) ((tilt_integrable h hl ht).const_mul _)
  intro y
  change tilt K l t y * laplace (information K t) y ≤ n/t * tilt K l t y
  rw [laplace_information h, mul_comm (n/t)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg (moment_nonneg h _ _ _) (sq_nonneg _))) (tilt_pos h _ _ _).le

theorem integrated_heat_equation (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    HasDerivAt (mass K l) (-l/2 * weightedLaplace K l t) t := by
  have e (y : Fin n → ℝ) :
      dtTilt K l t y =
        (-(1+l)/2) * (tilt K l t y * laplace (information K t) y -
          tilt K l t y * gradientSquare (information K t) y) := by
    rw [dtTilt,(information_time h ht y).unique (information_heat_equation h ht y)]
    ring
  have he := mass_time h hl ht
  simp_rw [e] at he
  rw [integral_const_mul,
      integral_sub (laplace_integrable h hl ht) (gradient_integrable h hl ht)] at he
  change HasDerivAt _ (-(1+l)/2 * (weightedLaplace K l t - weightedGradient K l t)) _ at he
  convert he using 1
  rw [ibp h hl ht]
  ring

def entropyRate (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) :=
  weightedLaplace K l t / (2*n*mass K l t)

theorem renyi_deriv (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t) :
    HasDerivAt (renyi K l) (entropyRate K l t) t := by
  have hp := mass_pos h hl ht
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  convert (((integrated_heat_equation h hl ht).log hp.ne').neg).div_const ((n:ℝ)*l) using 1
  unfold entropyRate
  field_simp
  ring

theorem rate_upper (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t) :
    t * entropyRate K l t ≤ 1/2 := by
  have hp := mass_pos h hl ht
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold entropyRate
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (weightedLaplace_upper h hl ht) (by positivity)) ht.le)
  exact le_of_eq (by field_simp; ring)

#print axioms ibp
#print axioms renyi_deriv
#print axioms rate_upper

end

end IntegerLatticeTiles
