import Averaging
import HeatProfile

/-!
The supporting-line bound for the exponential is applied directly to
the unnormalized integrands. The entropy integral therefore drops out
before the integration step.
-/

open MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {l t v : ℝ}

theorem exp_info (h : IsIntegerTile K) (l t : ℝ) (y : Fin n → ℝ) :
    tilt K l t y * Real.exp (l * information K t y) = heatDensity K t y := by
  rw [tilt_eq h,← Real.exp_add,show -(1+l) * information K t y + l*information K t y =
    -(information K t y) by ring,information,neg_neg,Real.exp_log (heatDensity_pos h t y)]

theorem tangent_info (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t)
    (y : Fin n → ℝ) :
    tilt K l t y * information K t y ≤
    (mass K l t / l) * heatDensity K t y +
      ((n:ℝ) * renyi K l t - 1/l) * tilt K l t y := by
  have hm := mass_pos h hl ht
  have H : Real.log (mass K l t) = -(l * (n * renyi K l t)) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold renyi
    field_simp
    ring
  have le := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (l * information K t y + Real.log (mass K l t))) (tilt_pos h l t y).le
  rw [Real.exp_add,Real.exp_log hm,← mul_assoc,exp_info h,H] at le
  apply le_of_mul_le_mul_left _ hl
  have q1 : l * (mass K l t/l) = mass K l t := mul_div_cancel₀ _ hl.ne'
  have q2 : l * (1/l) = 1 := mul_div_cancel₀ _ hl.ne'
  rw [mul_add,← mul_assoc l (mass K l t/l), q1,← mul_assoc l (_ - _),mul_sub l,q2]
  linarith only [le]

def penalty (v t : ℝ) := t / (2*v) - referenceEntropy v t - loss v (v/t)

theorem average_penalty (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t)
    (hv : 0 < v) :
    (t/2) * weightedGradient K l t + (t^2/(2*v)) * weightedLaplace K l t ≤
      (n:ℝ) * (renyi K l t + penalty v t) * mass K l t := by
  let a := (n:ℝ) * (renyi K l t + penalty v t) - 1/l
  have le : (∫ y, (t/2) * (tilt K l t y * gradientSquare (information K t) y) +
      (t^2/(2*v)) * (tilt K l t y * laplace (information K t) y)) ≤
      ∫ y, (mass K l t/l) * heatDensity K t y + a * tilt K l t y := by
    apply integral_mono (((gradient_integrable h hl ht).const_mul _).add
        ((laplace_integrable h hl ht).const_mul _))
      (((heat_integrable h ht).const_mul _).add ((tilt_integrable h hl ht).const_mul _))
    intro y
    have hp := mul_le_mul_of_nonneg_left (differential_penalty h ht hv y) (tilt_pos h l t y).le
    have e : t / (2*v) - Real.log (1 + t/v) / 2 - loss v (v/t) = penalty v t := rfl
    rw [e] at hp
    simp only [a,Pi.add_apply]
    linarith only [hp,tangent_info h hn hl ht y]
  rw [integral_add ((gradient_integrable h hl ht).const_mul _)
          ((laplace_integrable h hl ht).const_mul _),
      integral_add ((heat_integrable h ht).const_mul _) ((tilt_integrable h hl ht).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
      heat_unit h ht] at le
  refine le_trans le (le_of_eq ?_)
  change (mass K l t/l)*1 + a * mass K l t = _
  unfold a
  ring

theorem entropy_flow (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t)
    (hv : 0 < v) :
    t * (1 + t/v - l/(1+l)) * entropyRate K l t ≤
      renyi K l t + t/(2*v) - referenceEntropy v t - loss v (v/t) := by
  have hp := mass_pos h hl ht
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) * mass K l t by positivity)
  have hl' : 0 < 1+l := by positivity
  have e : t * (1 + t/v - l/(1+l)) * entropyRate K l t * ((n:ℝ)*mass K l t) =
      (t/2) * weightedGradient K l t + (t^2/(2*v)) * weightedLaplace K l t := by
    rw [entropyRate,ibp h hl ht]
    field_simp
    ring
  rw [e]
  apply le_trans (average_penalty h hn hl ht hv)
  unfold penalty
  exact le_of_eq (by ring)

def entropyProfile := profile (loss entropyScale) entropyScale

theorem renyi_lower (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t) :
    entropyProfile t - (l/(1+l))/2 ≤ renyi K l t :=
  renyi_profile_bound (loss_continuous entropyScale_pos) entropyScale_pos (by positivity)
    (fun _ hs => ⟨_,renyi_deriv h hn hl hs,rate_upper h hn hl hs,
      entropy_flow h hn hl hs entropyScale_pos⟩)
    (fun _ hs => initial_entropy h hn hl hs) ht

#print axioms average_penalty
#print axioms entropy_flow
#print axioms renyi_lower

end

end IntegerLatticeTiles
