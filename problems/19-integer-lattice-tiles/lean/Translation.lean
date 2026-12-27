import SpatialDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Euclidean integration by parts for a single coordinate. Integrating
over a unit interval of translations removes any boundary term at
infinity. The integrability hypotheses refer to the function and
its derivative, both on the entire space.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ}

theorem slide_eq_add (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    slide y i s = y + slide 0 i s := by
  ext j
  by_cases hj : j = i <;> simp [slide,hj]

theorem continuous_slide (y : Fin n → ℝ) (i : Fin n) : Continuous (slide y i) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i <;> simp only [slide, hj, if_true, if_false] <;> fun_prop

theorem integral_partial_zero (i : Fin n)
    {f d : (Fin n → ℝ) → ℝ}
    (ifn : Integrable f) (idn : Integrable d)
    (cd : Continuous d)
    (hd : ∀ y s, HasDerivAt (fun u => f (slide y i u)) (d (slide y i s)) s) :
    (∫ y, d y) = 0 := by
  let g := fun (y : Fin n → ℝ) (s : ℝ) => d (y + slide 0 i s)
  have cc : Continuous (Function.uncurry g) :=
    cd.comp (continuous_fst.add ((continuous_slide 0 i).comp continuous_snd))
  have shift (s : ℝ) : (∫ y, g y s) = ∫ y, d y :=
    integral_add_right_eq_self d (slide 0 i s)
  have hi : Integrable (Function.uncurry g) (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    apply (integrable_prod_iff' cc.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun s => idn.comp_add_right (slide 0 i s)
    · have e (s : ℝ) : (∫ y, ‖Function.uncurry g (y,s)‖) = ∫ y, ‖d y‖ :=
        integral_add_right_eq_self (fun y => ‖d y‖) (slide 0 i s)
      simp_rw [e]
      exact integrableOn_Icc_iff_integrableOn_Ioc.mp
        (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  have ftc (y : Fin n → ℝ) :
      (∫ s in Ioc (0:ℝ) 1, g y s) = f (y + slide 0 i 1) - f y := by
    have e : (∫ s in (0:ℝ)..1, d (slide y i s)) =
        f (slide y i 1) - f (slide y i 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (slide y i s))
        (f' := fun s => d (slide y i s)) (fun s _ => hd y s)
        ((cd.comp (continuous_slide y i)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one,slide_zero] at e
    simp_rw [slide_eq_add y] at e
    exact e
  calc
    (∫ y, d y) = ∫ s in Ioc (0:ℝ) 1, ∫ y, g y s := by
      simp_rw [shift]
      rw [setIntegral_const,Measure.real,Real.volume_Ioc]
      simp
    _ = ∫ y, ∫ s in Ioc (0:ℝ) 1, g y s := (integral_integral_swap hi).symm
    _ = 0 := by
      simp_rw [ftc]
      rw [integral_sub (ifn.comp_add_right _) ifn,integral_add_right_eq_self,sub_self]

#print axioms integral_partial_zero

end

end IntegerLatticeTiles
