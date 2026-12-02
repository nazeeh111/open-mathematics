import EntropyGap
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure

/-! Integration of a Gaussian kernel over a fundamental domain for `ℤⁿ`. -/

open scoped BigOperators
open MeasureTheory

namespace IntegerLatticeTiles

def integerCoordinates (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun z i := (z i : ℝ)
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp

instance integerTranslation (n : ℕ) : AddAction (Fin n → ℤ) (Fin n → ℝ) :=
  AddAction.compHom _ (integerCoordinates n)

private theorem integerTranslation_apply {n : ℕ} (z : Fin n → ℤ) (x : Fin n → ℝ) (i : Fin n) :
    (z +ᵥ x) i = (z i : ℝ) + x i := rfl

instance {n : ℕ} : MeasurableVAdd (Fin n → ℤ) (Fin n → ℝ) where
  measurable_const_vadd z := by
    change Measurable (fun x => integerCoordinates n z + x)
    exact measurable_const.add measurable_id
  measurable_vadd_const x := measurable_of_countable (· +ᵥ x)

instance {n : ℕ} {μ : Measure (Fin n → ℝ)} [Measure.IsAddLeftInvariant μ] :
    VAddInvariantMeasure (Fin n → ℤ) (Fin n → ℝ) μ where
  measure_preimage_vadd z _ hs :=
    (measurePreserving_add_left μ (integerCoordinates n z)).measure_preimage hs.nullMeasurableSet

/-- The half-open centered cube in real coordinates. -/
def centeredCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Set.Ico (-(1 / 2) : ℝ) (1 / 2))

theorem measurableSet_centeredCube (n : ℕ) : MeasurableSet (centeredCube n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem centeredCube_isAddFundamentalDomain (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    IsAddFundamentalDomain (Fin n → ℤ) (centeredCube n) μ := by
  apply IsAddFundamentalDomain.mk' (measurableSet_centeredCube n).nullMeasurableSet
  intro x
  refine ⟨fun i => -nearestInt (x i), ?_, ?_⟩
  · apply Set.mem_univ_pi.mpr
    intro i
    rw [integerTranslation_apply, Int.cast_neg, neg_add_eq_sub]
    exact centered_bounds (x i)
  · intro z hz
    ext i
    obtain ⟨hmin, hmax⟩ := Set.mem_univ_pi.mp hz i
    have centered_shift :
        centered ((z i : ℝ) + x i) = (z i : ℝ) + x i :=
      centered_eq_self _ (by simpa only [integerTranslation_apply] using hmin)
        (by simpa only [integerTranslation_apply] using hmax)
    rw [add_comm, centered_add_int] at centered_shift
    have hcast : (z i : ℝ) = (-nearestInt (x i) : ℤ) := by
      rw [Int.cast_neg]
      unfold centered at centered_shift
      linarith
    exact_mod_cast hcast

noncomputable def gaussianKernel {n : ℕ} (β : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ i, (x i) ^ 2) / (2 * β))

/-- The unnormalized Gaussian kernel has at least as much mass on the centered
cube as on any measurable, finite-measure fundamental domain for the same
integer translations. The measure is invariant under translations. -/
theorem integral_gaussianKernel_le_centeredCube {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [Measure.IsAddLeftInvariant μ] {K : Set (Fin n → ℝ)} {β : ℝ} (hβ : 0 < β)
    (hK : IsAddFundamentalDomain (Fin n → ℤ) K μ) (hKm : MeasurableSet K)
    (hKf : μ K ≠ ⊤) :
    ∫ x in K, gaussianKernel β x ∂μ ≤ ∫ x in centeredCube n, gaussianKernel β x ∂μ := by
  let C := centeredCube n
  let folded : (Fin n → ℝ) → ℝ := fun x => gaussianKernel β (fun i => centered (x i))
  have coord : Measurable centered := by
    have castMeas : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
    exact measurable_id.sub
      (castMeas.comp (Int.measurable_floor.comp (measurable_id.add_const (1 / 2))))
  have hfold : Measurable folded := by
    have hcomp : Measurable (fun x : Fin n → ℝ => fun i => centered (x i)) :=
      measurable_pi_lambda _ (fun i => coord.comp (measurable_pi_apply i))
    exact (by unfold gaussianKernel; fun_prop : Measurable (gaussianKernel β)).comp hcomp
  have hraw : Measurable (gaussianKernel (n := n) β) := by unfold gaussianKernel; fun_prop
  have hbound (x : Fin n → ℝ) : ‖gaussianKernel β x‖ ≤ 1 := by
    rw [gaussianKernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))) (by linarith)
  have hint : IntegrableOn (gaussianKernel β) K μ :=
    μ.integrableOn_of_bounded hKf hraw.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hfoldint : IntegrableOn folded K μ :=
    μ.integrableOn_of_bounded hKf hfold.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => hbound (fun i => centered (x i))))
  have hperiodic (z : Fin n → ℤ) (x : Fin n → ℝ) : folded (z +ᵥ x) = folded x := by
    have hc (i : Fin n) : centered ((z +ᵥ x) i) = centered (x i) := by
      rw [integerTranslation_apply, add_comm, centered_add_int]
    simp only [folded, gaussianKernel, hc]
  calc
    (∫ x in K, gaussianKernel β x ∂μ) ≤ ∫ x in K, folded x ∂μ := by
      apply setIntegral_mono_on hint hfoldint hKm
      intro x _
      simpa [gaussianKernel, folded, squaredDistance] using
        gaussian_kernel_le_centered x (fun _ => 0) hβ
    _ = ∫ x in C, folded x ∂μ :=
      hK.setIntegral_eq (centeredCube_isAddFundamentalDomain n μ) hperiodic
    _ = ∫ x in C, gaussianKernel β x ∂μ := by
      apply setIntegral_congr_fun (measurableSet_centeredCube n)
      intro x hx
      have hc (i : Fin n) : centered (x i) = x i :=
        centered_eq_self _ (Set.mem_univ_pi.mp hx i).1 (Set.mem_univ_pi.mp hx i).2
      simp only [folded, gaussianKernel, hc]

/-- The same comparison holds for a Gaussian kernel with any mean vector. -/
theorem integral_shifted_gaussianKernel_le_centeredCube {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [Measure.IsAddLeftInvariant μ] {K : Set (Fin n → ℝ)} {β : ℝ} (hβ : 0 < β)
    (hK : IsAddFundamentalDomain (Fin n → ℤ) K μ) (hKm : MeasurableSet K)
    (hKf : μ K ≠ ⊤) (a : Fin n → ℝ) :
    ∫ x in K, gaussianKernel β (x - a) ∂μ ≤
      ∫ x in centeredCube n, gaussianKernel β x ∂μ := by
  let shift := Equiv.addLeft (-a)
  have hpres : MeasurePreserving shift μ μ := measurePreserving_add_left μ (-a)
  have hemb : MeasurableEmbedding shift := measurableEmbedding_addLeft (-a)
  have hsh : IsAddFundamentalDomain (Fin n → ℤ) (shift '' K) μ := by
    refine hK.image_of_equiv shift ?_ (Equiv.refl _) ?_
    · simpa [shift] using (measurePreserving_add_left μ a).quasiMeasurePreserving
    · intro z x
      change -a + (integerCoordinates n z + x) = integerCoordinates n z + (-a + x)
      exact add_left_comm _ _ _
  have hshm : MeasurableSet (shift '' K) := hemb.measurableSet_image.mpr hKm
  have hshf : μ (shift '' K) ≠ ⊤ := by
    rw [← hpres.measure_preimage hshm.nullMeasurableSet, Set.preimage_image_eq _ shift.injective]
    exact hKf
  calc
    (∫ x in K, gaussianKernel β (x - a) ∂μ) = ∫ x in shift '' K, gaussianKernel β x ∂μ := by
      have hshift := (hpres.setIntegral_image_emb hemb (gaussianKernel β) K).symm
      change (∫ x in K, gaussianKernel β (-a + x) ∂μ) =
        ∫ x in shift '' K, gaussianKernel β x ∂μ at hshift
      simpa only [neg_add_eq_sub] using hshift
    _ ≤ ∫ x in centeredCube n, gaussianKernel β x ∂μ :=
      integral_gaussianKernel_le_centeredCube hβ hsh hshm hshf

end IntegerLatticeTiles
