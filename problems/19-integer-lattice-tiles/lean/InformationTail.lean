import AveragedPenalty

/-!
Information under Gaussian perturbations of a uniform point of the
tile. The integrable unit density here is the convolution itself.
The lower-tail bound holds for every positive dimension, positive
variance and positive deviation.
-/

open MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {l t ε : ℝ}

theorem information_markov (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (a : ℝ) :
    (∫ y in {y | information K t y ≤ a}, heatDensity K t y) ≤
      Real.exp (l*a) * mass K l t := by
  let S := {y | information K t y ≤ a}
  have ms : MeasurableSet S :=
    measurableSet_le (continuous_info h t).measurable measurable_const
  calc
    _ ≤ ∫ y in S, Real.exp (l*a) * tilt K l t y := by
      apply setIntegral_mono_on (heat_integrable h ht).integrableOn
        ((tilt_integrable h hl ht).const_mul _).integrableOn ms
      intro y hy
      change information K t y ≤ a at hy
      rw [← exp_info h l t y, mul_comm (tilt K l t y)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hl.le)) (tilt_pos h _ _ _).le
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact setIntegral_le_integral (tilt_integrable h hl ht)
        (Filter.Eventually.of_forall fun y => (tilt_pos h _ _ _).le)

theorem information_tail (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t) (he : 0 < ε) :
    (∫ y in {y | information K t y ≤ (n:ℝ) * (entropyProfile t - ε)}, heatDensity K t y)
      ≤ Real.exp (-(n:ℝ) * ε^2/2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := renyi_lower h hn he ht
  have hd : ε/(1+ε) ≤ ε := div_le_self he.le (by linarith)
  have hb : entropyProfile t - ε/2 ≤ renyi K ε t := by linarith only [hd,hl]
  have hm : Real.log (mass K ε t) = -((n:ℝ)*ε) * renyi K ε t := by
    rw [renyi]
    field_simp
  refine le_trans (information_markov h he ht _) ?_
  rw [← Real.exp_log (mass_pos h he ht),← Real.exp_add,hm]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ (n:ℝ)*ε by positivity)
  linarith only [hh]

#print axioms information_markov
#print axioms information_tail

end

end IntegerLatticeTiles
