import PositiveLoss
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
A normalized Gaussian convolution on the Euclidean coordinate space.
We derive the unit integral, positivity, and the exponential
bound on each cell probability.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ}

def kernel (t : ℝ) (z : Fin n → ℝ) := amplitude t ^ n * gaussianKernel t z

theorem kernel_pos (t : ℝ) (z : Fin n → ℝ) : 0 < kernel t z :=
  mul_pos (pow_pos (amplitude_pos _) _) (Real.exp_pos _)

theorem kernel_continuous (t : ℝ) : Continuous (kernel (n := n) t) := by
  unfold kernel gaussianKernel
  fun_prop

theorem kernel_prod (t : ℝ) (z : Fin n → ℝ) :
    kernel t z = ∏ i, densityOne t (z i) := by
  simp only [kernel, densityOne, gaussianKernel, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, div_eq_mul_inv,
    ← Finset.sum_mul, ← Finset.sum_neg_distrib]

theorem kernel_unit (n : ℕ) (ht : 0 < t) :
    (∫ z : Fin n → ℝ, kernel t z) = 1 := by
  simp_rw [kernel_prod]
  simpa only [Fintype.card_fin, gaussian_unit ht, one_pow] using
    integral_fintype_prod_eq_pow (Fin n) (densityOne t)

theorem kernel_translate (ht : 0 < t) (x : Fin n → ℝ) :
    (∫ y, kernel t (y - x)) = 1 := by
  simp only [sub_eq_add_neg]
  rw [integral_add_right_eq_self, kernel_unit n ht]

theorem kernel_symm (t : ℝ) (x y : Fin n → ℝ) :
    kernel t (x - y) = kernel t (y - x) := by
  rw [kernel_prod,kernel_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.sub_apply,densityOne]
  rw [show (x i - y i)^2 = (y i - x i)^2 by ring]

theorem heat_eq (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Fin n → ℝ) :
    heatDensity K t y = ∫ x in coordinates K, kernel t (y - x) := by
  simp_rw [kernel_symm t y]
  simp only [kernel, integral_const_mul]
  rfl

theorem tile_average (h : IsIntegerTile K) (c : ℝ) :
    (∫ _x in coordinates K, c) = c := by
  rw [setIntegral_const, Measure.real, tile_coordinate_volume h]
  simp

/-- Integrate a nonnegative translation kernel in either order. -/
theorem average_kernel (h : IsIntegerTile K) {f : (Fin n → ℝ) → ℝ}
    (hc : Continuous f) (pos : ∀ x, 0 ≤ f x) (mass : (∫ x, f x) ≠ 0) :
    (∫ y, ∫ x in coordinates K, f (y - x)) = ∫ x, f x := by
  let g := fun y x : Fin n → ℝ => f (y - x)
  have cc : Continuous (Function.uncurry g) :=
    hc.comp (continuous_fst.sub continuous_snd)
  have shift (x : Fin n → ℝ) : (∫ y, g y x) = ∫ y, f y := by
    simp only [g,sub_eq_add_neg]
    rw [integral_add_right_eq_self]
  have hi : Integrable (Function.uncurry g) (volume.prod (volume.restrict (coordinates K))) := by
    apply (integrable_prod_iff' cc.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall (fun x =>
        Integrable.of_integral_ne_zero ((shift x).trans_ne mass))
    · have e (x : Fin n → ℝ) : (∫ y, ‖Function.uncurry g (y,x)‖) = ∫ y, f y := by
        have a (y : Fin n → ℝ) : ‖g y x‖ = g y x :=
          (Real.norm_eq_abs _).trans (abs_of_nonneg (pos _))
        change (∫ y, ‖g y x‖) = _
        simp_rw [a]
        exact shift x
      simp_rw [e]
      exact continuous_const.continuousOn.integrableOn_compact (coordinates_compact h)
  change (∫ y, ∫ x in coordinates K, g y x) = _
  rw [integral_integral_swap hi]
  simp_rw [shift]
  exact tile_average h _

theorem heat_unit (h : IsIntegerTile K) (ht : 0 < t) :
    (∫ y, heatDensity K t y) = 1 := by
  simp_rw [heat_eq]
  exact (average_kernel h (kernel_continuous t) (fun y => (kernel_pos t y).le)
    ((kernel_unit n ht).trans_ne one_ne_zero)).trans (kernel_unit n ht)

theorem heat_integrable (h : IsIntegerTile K) (ht : 0 < t) :
    Integrable (heatDensity K t) := Integrable.of_integral_ne_zero
  ((heat_unit h ht).trans_ne one_ne_zero)

theorem heat_le (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    heatDensity K t y ≤ intervalMass t (amplitude t) ^ n := by
  have hu := tile_gaussian_mass h ht (amplitude_pos t).le y
  rw [integral_const_mul] at hu
  exact hu

theorem heat_le_one (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    heatDensity K t y ≤ 1 :=
  (heat_le h ht y).trans (pow_le_one₀ (intervalMass_pos (amplitude_pos _)).le
    (intervalMass_lt_one ht).le)

theorem information_nonneg (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    0 ≤ information K t y :=
  neg_nonneg.mpr (Real.log_nonpos (heatDensity_pos h t y).le (heat_le_one h ht y))

#print axioms heat_unit
#print axioms heat_le_one

end

end IntegerLatticeTiles
