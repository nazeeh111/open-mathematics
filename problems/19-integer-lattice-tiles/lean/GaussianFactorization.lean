import GaussianMass
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Product formula for a Gaussian kernel on the centered cube. -/

open scoped BigOperators
open MeasureTheory

namespace IntegerLatticeTiles

/-- The cube mass splits into its one-dimensional factors. The scalar `a`
is the normalization of one coordinate. -/
theorem gaussianKernel_centeredCube_eq_pow (n : ℕ) (β a : ℝ) :
    (∫ x in centeredCube n, a ^ n * gaussianKernel β x) =
      (∫ z in Set.Ico (-(1 / 2) : ℝ) (1 / 2), a * Real.exp (-(z ^ 2) / (2 * β))) ^ n := by
  let I := Set.Ico (-(1 / 2) : ℝ) (1 / 2)
  let f : ℝ → ℝ := fun z => a * Real.exp (-(z ^ 2) / (2 * β))
  have hI : MeasurableSet I := measurableSet_Ico
  have product (x : Fin n → ℝ) :
      ∏ i, f (x i) = a ^ n * gaussianKernel β x := by
    simp only [f, gaussianKernel, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, div_eq_mul_inv,
      ← Finset.sum_mul, ← Finset.sum_neg_distrib]
  have indicator_product (x : Fin n → ℝ) :
      (∏ i, I.indicator f (x i)) =
        (centeredCube n).indicator (fun y => a ^ n * gaussianKernel β y) x := by
    by_cases hx : x ∈ centeredCube n
    · rw [Set.indicator_of_mem hx, ← product x]
      exact Finset.prod_congr rfl (fun i _ =>
        Set.indicator_of_mem (Set.mem_univ_pi.mp hx i) _)
    · rw [Set.indicator_of_not_mem hx]
      have hnot : ¬ ∀ i, x i ∈ I := fun h => hx (Set.mem_univ_pi.mpr h)
      push_neg at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)
  calc
    (∫ x in centeredCube n, a ^ n * gaussianKernel β x) =
        ∫ x : Fin n → ℝ, ∏ i, I.indicator f (x i) := by
      rw [← integral_indicator (measurableSet_centeredCube n)]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (indicator_product x).symm))
    _ = (∫ z : ℝ, I.indicator f z) ^ n := by
      simpa only [Fintype.card_fin] using
        (integral_fintype_prod_eq_pow (Fin n) (I.indicator f))
    _ = (∫ z in I, f z) ^ n := by rw [integral_indicator hI]

/-- The centered interval's one-dimensional mass bounds the normalized
Gaussian mass of any integer-lattice fundamental domain. -/
theorem gaussian_mass_le_interval_pow {n : ℕ} {K : Set (Fin n → ℝ)} {β a : ℝ}
    (hβ : 0 < β) (ha : 0 ≤ a)
    (hK : IsAddFundamentalDomain (Fin n → ℤ) K volume) (hKm : MeasurableSet K)
    (hKf : volume K ≠ ⊤) (m : Fin n → ℝ) :
    (∫ x in K, a ^ n * gaussianKernel β (x - m)) ≤
      (∫ z in Set.Ico (-(1 / 2) : ℝ) (1 / 2), a * Real.exp (-(z ^ 2) / (2 * β))) ^ n := by
  rw [← gaussianKernel_centeredCube_eq_pow n β a, integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_shifted_gaussianKernel_le_centeredCube hβ hK hKm hKf m) (pow_nonneg ha _)

end IntegerLatticeTiles
