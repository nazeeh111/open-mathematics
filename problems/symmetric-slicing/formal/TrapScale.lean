import Trap
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Dilation and the fixed-dimensional trapping problem

The bodies in this file are compact, convex, invariant under negation, and have
positive Lebesgue measure. A centered parallelepiped is an invertible linear
image of the centered unit cube. Every such body can be shrunk into the cube.
The trapping law only sees the intersection with the cube, which is why the
equality condition for a trap is imposed on its intersection.
-/

noncomputable section
open MeasureTheory
open scoped Pointwise

namespace Slicing.Trap
variable {d : ℕ} {A : Set (Point d)} {c : ℝ}

/-- Positive real Lebesgue measure is the full-dimensionality condition. -/
structure Body (A : Set (Point d)) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  symmetric : ∀ x, -x ∈ A ↔ x ∈ A
  positive : 0 < volume.real A


/-- Equivalence with the usual nonempty-interior definition of a body. -/
theorem body_iff_interior :
    Body A ↔ IsCompact A ∧ Convex ℝ A ∧ (∀ x, -x ∈ A ↔ x ∈ A) ∧ (interior A).Nonempty := by
  constructor
  · intro h
    refine ⟨h.compact, h.convex, h.symmetric, ?_⟩
    rw [h.convex.interior_nonempty_iff_affineSpan_eq_top]
    by_contra he
    exact (ENNReal.toReal_pos_iff.mp h.positive).1.ne'
      (measure_mono_null (subset_affineSpan ℝ A)
        (Measure.addHaar_affineSubspace volume _ he))
  · rintro ⟨hc, hv, hs, hn⟩
    exact ⟨hc, hv, hs, ENNReal.toReal_pos_iff.mpr
      ⟨Measure.measure_pos_of_nonempty_interior volume hn, hc.measure_lt_top⟩⟩

/-- A centered parallelepiped is the image of the cube by a linear isomorphism. -/
def Parallelepiped (A : Set (Point d)) : Prop :=
  ∃ L : Point d ≃ₗ[ℝ] Point d, L '' box d = A

theorem Body.measurable (h : Body A) : MeasurableSet A :=
  h.compact.measurableSet

theorem Body.zero_mem (h : Body A) : (0 : Point d) ∈ A := by
  have hne : A.Nonempty := by
    by_contra hempty
    have hp := h.positive
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x, hx⟩ := hne
  simpa [midpoint_eq_smul_add] using h.convex.midpoint_mem hx ((h.symmetric x).mpr hx)

theorem volume_dilate (hc : 0 < c) (A : Set (Point d)) :
    volume.real (c • A) = c ^ d * volume.real A := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hc.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _), Module.finrank_pi, Fintype.card_fin,
    measureReal_def]

theorem symmetric_dilate (hc : 0 < c) (h : ∀ x, -x ∈ A ↔ x ∈ A) (x : Point d) :
    -x ∈ c • A ↔ x ∈ c • A := by
  rw [← Set.preimage_smul_inv₀ hc.ne', Set.mem_preimage, Set.mem_preimage, smul_neg, h]

theorem Body.dilate (h : Body A) (hc : 0 < c) : Body (c • A) where
  compact := h.compact.image (by fun_prop)
  convex := h.convex.smul c
  symmetric := symmetric_dilate hc h.symmetric
  positive := by rw [volume_dilate hc]; exact mul_pos (pow_pos hc _) h.positive

theorem Parallelepiped.dilate (h : Parallelepiped A) (hc : 0 < c) :
    Parallelepiped (c • A) := by
  obtain ⟨L, rfl⟩ := h
  refine ⟨L.trans (LinearEquiv.smulOfNeZero ℝ (Point d) c hc.ne'), ?_⟩
  change (fun x => c • L x) '' box d = (fun x => c • x) '' (L '' box d)
  rw [Set.image_image]

theorem parallelepiped_dilate_iff (hc : 0 < c) :
    Parallelepiped (c • A) ↔ Parallelepiped A := by
  refine ⟨fun h => ?_, fun h => h.dilate hc⟩
  have hh := h.dilate (inv_pos.mpr hc)
  rwa [inv_smul_smul₀ hc.ne'] at hh

/-- Shrinking by a positive factor can simultaneously ensure inclusion in the
original body and in the centered cube. -/
theorem Body.fit (h : Body A) :
    ∃ c : ℝ, 0 < c ∧ c • A ⊆ A ∩ box d := by
  obtain ⟨R, hR, hb⟩ := h.compact.isBounded.exists_pos_norm_le
  let c := (2 * (R + 1))⁻¹
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c, hc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨h.convex.smul_mem_of_zero_mem h.zero_mem hx ⟨hc.le, hc1⟩, ?_⟩
  apply Set.mem_univ_pi.mpr
  intro i
  change -(1 / 2 : ℝ) ≤ c * x i ∧ c * x i ≤ 1 / 2
  rw [← abs_le, abs_mul, abs_of_pos hc]
  have hi : |x i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans (hb x hx)
  rw [show c = (2 * (R + 1))⁻¹ from rfl, inv_mul_le_iff₀ (by linarith : 0 < 2 * (R + 1))]
  linarith

theorem box_compact (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem box_convex (d : ℕ) : Convex ℝ (box d) :=
  convex_pi fun _ _ => convex_Icc _ _

theorem box_symmetric (x : Point d) : -x ∈ box d ↔ x ∈ box d := by
  simp only [box, Set.mem_univ_pi, Pi.neg_apply, Set.mem_Icc, ← abs_le, abs_neg]

theorem Body.inter_box (h : Body A) : Body (A ∩ box d) where
  compact := h.compact.inter_right (box_compact d).isClosed
  convex := h.convex.inter (box_convex d)
  symmetric x := by simp only [Set.mem_inter_iff, h.symmetric, box_symmetric]
  positive := by
    obtain ⟨c, hc, hs⟩ := h.fit
    exact lt_of_lt_of_le (h.dilate hc).positive (measureReal_mono hs
      (h.compact.inter_right (box_compact d).isClosed).measure_lt_top.ne)

theorem Body.cube_mass_pos (h : Body A) : 0 < (cube d).real A := by
  rw [cube_mass h.measurable]
  exact h.inter_box.positive


section Linear

variable (L : Point d ≃ₗ[ℝ] Point d)

theorem volume_linear (A : Set (Point d)) :
    volume.real (L '' A) = |LinearMap.det L.toLinearMap| * volume.real A := by
  change volume.real (L.toLinearMap '' A) = _
  rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]

theorem Body.linear (h : Body A) : Body (L '' A) where
  compact := h.compact.image L.toContinuousLinearEquiv.continuous
  convex := h.convex.linear_image L.toLinearMap
  symmetric y := by
    have hmem (x : Point d) : L x ∈ L '' A ↔ x ∈ A := by
      change x ∈ L ⁻¹' (L '' A) ↔ x ∈ A
      rw [Set.preimage_image_eq _ L.injective]
    obtain ⟨x, rfl⟩ := L.surjective y
    rw [← map_neg, hmem, hmem, h.symmetric]
  positive := by
    rw [volume_linear]
    exact mul_pos (abs_pos.mpr L.isUnit_det'.ne_zero) h.positive

/-- The image of the uniform law is uniform on the image. -/
theorem Body.map_uniform_linear (h : Body A) :
    Measure.map L (ProbabilityTheory.cond volume A) =
      ProbabilityTheory.cond volume (L '' A) := by
  let f : Point d →ₗ[ℝ] Point d := L.toLinearMap
  have hf : LinearMap.det f ≠ 0 := L.isUnit_det'.ne_zero
  have hpos := abs_pos.mpr hf
  have hmap : Measure.map f (volume.restrict A) =
      ((volume : Measure (Point d)).map f).restrict (f '' A) := by
    rw [Measure.restrict_map f.continuous_of_finiteDimensional.measurable
      (h.compact.image f.continuous_of_finiteDimensional).measurableSet,
      Set.preimage_image_eq _ (show Function.Injective f from L.injective)]
  change Measure.map f (ProbabilityTheory.cond volume A) = ProbabilityTheory.cond volume (f '' A)
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul, hmap,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf, Measure.restrict_smul,
    Measure.addHaar_image_linearMap, smul_smul, abs_inv, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]

theorem Body.uniform_probability (h : Body A) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume A) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (ENNReal.toReal_pos_iff.mp h.positive).1.ne' (ENNReal.toReal_pos_iff.mp h.positive).2.ne

theorem Body.uniform_integrable (h : Body A) {f : Point d → ℝ} (hf : Continuous f) :
    Integrable f (ProbabilityTheory.cond volume A) :=
  Integrable.smul_measure (hf.continuousOn.integrableOn_compact h.compact)
    (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp h.positive).1.ne')

theorem Body.uniform_moments (h : Body A) : HasMoments (ProbabilityTheory.cond volume A) :=
  fun i j => h.uniform_integrable ((continuous_apply i).mul (continuous_apply j))

theorem Body.covariance_pos (h : Body A) :
    0 < (covariance (ProbabilityTheory.cond volume A)).det := by
  have := h.uniform_probability
  change 0 < (covariance (conditional volume A)).det
  rw [conditional_covariance volume h.symmetric]
  exact (moment_posDef _ ProbabilityTheory.cond_absolutelyContinuous h.uniform_moments).det_pos

/-- Multiplying all columns by L multiplies the mixed determinant moment by
the square of det L. This is a second use of Andréief's identity. -/
theorem Body.det_moment_linear (h : Body A) :
    (moment (ProbabilityTheory.cond volume (L '' A))).det =
      LinearMap.det L.toLinearMap ^ 2 * (moment (ProbabilityTheory.cond volume A)).det := by
  let ν := ProbabilityTheory.cond volume A
  have hν : IsProbabilityMeasure ν := h.uniform_probability
  have hL : Continuous L := L.toContinuousLinearEquiv.continuous
  have hm : moment (ProbabilityTheory.cond volume (L '' A)) = mixedMoment ν L L := by
    rw [← h.map_uniform_linear L]
    ext i j
    have hij : Measurable (fun x : Point d => x i * x j) := by fun_prop
    exact integral_map (μ := ν) (f := fun x : Point d => x i * x j)
      hL.measurable.aemeasurable hij.aestronglyMeasurable
  have hi : ∀ i j, Integrable (fun x => L x i * L x j) ν := fun i j =>
    h.uniform_integrable (((continuous_apply i).comp hL).mul ((continuous_apply j).comp hL))
  have hcol (X : Fin d → Point d) :
      columns L X = LinearMap.toMatrix' L.toLinearMap * columns id X := by
    ext i j
    exact (congrFun (LinearMap.toMatrix'_mulVec L.toLinearMap (X j)) i).symm
  have hfac : 0 < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  apply mul_left_cancel₀ hfac.ne'
  rw [hm, ← andreief ν L L hi, mul_left_comm (Nat.factorial d : ℝ),
    ← integral_weight ν h.uniform_moments, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  change (columns L X).det * (columns L X).det = LinearMap.det L.toLinearMap ^ 2 * weight X
  rw [hcol, Matrix.det_mul, LinearMap.det_toMatrix', ← sq, mul_pow, weight]

theorem Body.det_covariance_linear (h : Body A) :
    (covariance (ProbabilityTheory.cond volume (L '' A))).det =
      LinearMap.det L.toLinearMap ^ 2 * (covariance (ProbabilityTheory.cond volume A)).det := by
  change (covariance (conditional volume (L '' A))).det =
    LinearMap.det L.toLinearMap ^ 2 * (covariance (conditional volume A)).det
  rw [conditional_covariance volume (h.linear L).symmetric, conditional_covariance volume h.symmetric]
  exact h.det_moment_linear L

theorem Body.gap_linear (h : Body A) : uniformGap (L '' A) = uniformGap A := by
  have hs := h.linear L
  have hp : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr L.isUnit_det'.ne_zero
  rw [uniformGap, uniformGap, shannon_uniform hs.measurable hs.positive,
    shannon_uniform h.measurable h.positive, volume_linear, h.det_covariance_linear L,
    ← sq_abs (LinearMap.det L.toLinearMap), Real.log_mul hp.ne' h.positive.ne',
    Real.log_mul (pow_pos hp _).ne' h.covariance_pos.ne', Real.log_pow]
  push_cast
  ring

end Linear

theorem Body.gap_dilate (h : Body A) (hc : 0 < c) :
    uniformGap (c • A) = uniformGap A :=
  h.gap_linear (LinearEquiv.smulOfNeZero ℝ (Point d) c hc.ne')

theorem volume_box (d : ℕ) : volume (box d) = 1 := by
  have h := measure_univ (μ := cube d)
  rwa [cube_eq, Measure.restrict_apply_univ] at h

theorem volumeReal_box (d : ℕ) : volume.real (box d) = 1 := by
  rw [measureReal_def, volume_box, ENNReal.toReal_one]

theorem box_body (d : ℕ) : Body (box d) :=
  ⟨box_compact d, box_convex d, box_symmetric, by rw [volumeReal_box]; exact zero_lt_one⟩

theorem gap_box (d : ℕ) : uniformGap (box d) = 0 := by
  have he : conditional volume (box d) = cube d := by
    rw [conditional, ProbabilityTheory.cond, volume_box, inv_one, one_smul, cube_eq]
  rw [uniformGap, shannon_uniform (measurable_box d) (box_body d).positive,
    volumeReal_box, Real.log_one]
  change 0 - Real.log (covariance (conditional volume (box d))).det / 2 -
    (d : ℝ) * Real.log 12 / 2 = 0
  rw [conditional_covariance volume box_symmetric, he, det_moment_cube, Real.log_pow,
    Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

/-- Every centered parallelepiped attains equality, independently of the
conjectured inequality for general convex bodies. -/
theorem Parallelepiped.gap_eq_zero (h : Parallelepiped A) : uniformGap A = 0 := by
  obtain ⟨L, rfl⟩ := h
  rw [(box_body d).gap_linear L, gap_box]

theorem Body.trap_equality_of_parallelepiped (h : Body A)
    (he : Parallelepiped (A ∩ box d)) :
    (detLaw (cube d)).real (allIn d A) =
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) :=
  (cube_trap_gap_eq_iff h.measurable h.symmetric h.cube_mass_pos).mpr he.gap_eq_zero

/-- For an arbitrary trap the exponent is computed on its intersection with
the cube. For a sufficiently small copy of a body it is the body's own gap. -/
theorem Body.realizes_ratio (h : Body A) :
    ∃ c : ℝ, 0 < c ∧ c • A ⊆ box d ∧
      (detLaw (cube d)).real (allIn d (c • A)) /
        (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) (c • A)) =
        Real.exp (-2 * uniformGap A) := by
  obtain ⟨c, hc, hsub⟩ := h.fit
  have hi : c • A ⊆ box d := hsub.trans Set.inter_subset_right
  have hs := h.dilate hc
  refine ⟨c, hc, hi, ?_⟩
  rw [cube_trap_ratio_exp hs.measurable hs.symmetric hs.cube_mass_pos,
    Set.inter_eq_self_of_subset_left hi, h.gap_dilate hc]

/-- Fixed-dimensional equivalence of the uniform entropy inequality and the
trapping inequality for every symmetric convex body. -/
theorem uniform_iff_trapping (d : ℕ) :
    (∀ A : Set (Point d), Body A → 0 ≤ uniformGap A) ↔
    (∀ A : Set (Point d), Body A →
      (detLaw (cube d)).real (allIn d A) ≤
        (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A)) := by
  constructor
  · intro hall A h
    exact (cube_trap_gap_iff h.measurable h.symmetric h.cube_mass_pos).mpr
      (hall _ h.inter_box)
  · intro hall A h
    obtain ⟨c, hc, hsub⟩ := h.fit
    have hi : c • A ⊆ box d := hsub.trans Set.inter_subset_right
    have hs := h.dilate hc
    have hg := (cube_trap_gap_iff hs.measurable hs.symmetric hs.cube_mass_pos).mp (hall _ hs)
    rwa [Set.inter_eq_self_of_subset_left hi, h.gap_dilate hc] at hg

/-- This transfers the proposed equality classification. Neither direction
assumes the classification is known. -/
theorem equality_iff_trapping (d : ℕ) :
    (∀ A : Set (Point d), Body A → (uniformGap A = 0 ↔ Parallelepiped A)) ↔
    (∀ A : Set (Point d), Body A →
      ((detLaw (cube d)).real (allIn d A) =
        (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) ↔
       Parallelepiped (A ∩ box d))) := by
  constructor
  · intro hall A h
    exact (cube_trap_gap_eq_iff h.measurable h.symmetric h.cube_mass_pos).trans
      (hall _ h.inter_box)
  · intro hall A h
    obtain ⟨c, hc, hsub⟩ := h.fit
    have hi : c • A ⊆ box d := hsub.trans Set.inter_subset_right
    have hs := h.dilate hc
    have hg := (cube_trap_gap_eq_iff hs.measurable hs.symmetric hs.cube_mass_pos).symm.trans
      (hall _ hs)
    rwa [Set.inter_eq_self_of_subset_left hi, h.gap_dilate hc,
      parallelepiped_dilate_iff hc] at hg

/-- The dimension-free numerical constant appears as 12 raised to the
dimension in the determinant comparison. -/
theorem Body.gap_iff_covariance_bound (h : Body A) :
    0 ≤ uniformGap A ↔
      (covariance (ProbabilityTheory.cond volume A)).det ≤
        volume.real A ^ 2 * (1 / 12 : ℝ) ^ d := by
  have hx := pow_pos h.positive 2
  have hy : 0 < (1 / 12 : ℝ) ^ d := pow_pos (by norm_num) _
  rw [uniformGap, shannon_uniform h.measurable h.positive,
    ← Real.log_le_log_iff h.covariance_pos (mul_pos hx hy), Real.log_mul hx.ne' hy.ne',
    Real.log_pow, Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  push_cast
  constructor <;> intro h' <;> linarith

section Stability

variable {B : Set (Point d)}

private theorem Body.trapped_exp (h : Body A) (hi : A ⊆ box d) :
    (detLaw (cube d)).real (allIn d A) =
      Real.exp (((d : ℝ) + 2) * Real.log (volume.real A) - 2 * uniformGap A) := by
  have hr := cube_trap_ratio_exp h.measurable h.symmetric h.cube_mass_pos
  rw [iid_allIn, cube_mass h.measurable, Set.inter_eq_self_of_subset_left hi,
    div_eq_iff (pow_pos h.positive _).ne'] at hr
  rw [hr, ← Real.exp_log (pow_pos h.positive (d + 2)), Real.log_pow, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Monotonicity of the biased trapping event bounds how fast the entropy gap
can increase under inclusion. No slicing inequality is assumed. -/
theorem Body.gap_inclusion (ha : Body A) (hb : Body B) (hab : A ⊆ B) :
    uniformGap B - uniformGap A ≤
      ((d : ℝ) + 2) / 2 * Real.log (volume.real B / volume.real A) := by
  obtain ⟨c, hc, hi⟩ := hb.fit
  have hsub : c • A ⊆ c • B := (Set.smul_set_subset_smul_set_iff₀ hc.ne').mpr hab
  have hbox : c • B ⊆ box d := hi.trans Set.inter_subset_right
  have he : allIn d (c • A) ⊆ allIn d (c • B) := by
    intro X hX
    exact Set.mem_univ_pi.mpr fun i => hsub (Set.mem_univ_pi.mp hX i)
  have hm := measureReal_mono (μ := detLaw (cube d)) he (measure_ne_top _ _)
  rw [(ha.dilate hc).trapped_exp (hsub.trans hbox), (hb.dilate hc).trapped_exp hbox,
    Real.exp_le_exp, ha.gap_dilate hc, hb.gap_dilate hc, volume_dilate hc, volume_dilate hc,
    Real.log_mul (pow_pos hc _).ne' ha.positive.ne',
    Real.log_mul (pow_pos hc _).ne' hb.positive.ne'] at hm
  rw [Real.log_div hb.positive.ne' ha.positive.ne']
  linarith

private theorem Body.volume_term_nonneg (ha : Body A) (hb : Body B) (hab : A ⊆ B) :
    0 ≤ ((d : ℝ) + 2) / 2 * Real.log (volume.real B / volume.real A) :=
  mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div ha.positive).mpr
    (measureReal_mono hab hb.compact.measure_lt_top.ne)))

/-- A body sandwiched between A and a dilation of A has a nearby gap. This
is continuity as the dilation tends to one in a fixed dimension. -/
theorem Body.gap_between (ha : Body A) (hb : Body B) (hc : 0 < c)
    (hab : A ⊆ B) (hba : B ⊆ c • A) :
    |uniformGap B - uniformGap A| ≤ (d : ℝ) * (d + 2 : ℝ) / 2 * Real.log c := by
  have ht := ha.dilate hc
  have h₁ := ha.gap_inclusion hb hab
  have h₂ := hb.gap_inclusion ht hba
  rw [ha.gap_dilate hc] at h₂
  have he : ((d : ℝ) + 2) / 2 * Real.log (volume.real B / volume.real A) +
      ((d : ℝ) + 2) / 2 * Real.log (volume.real (c • A) / volume.real B) =
      (d : ℝ) * (d + 2 : ℝ) / 2 * Real.log c := by
    rw [Real.log_div hb.positive.ne' ha.positive.ne', Real.log_div ht.positive.ne' hb.positive.ne',
      volume_dilate hc, Real.log_mul (pow_pos hc _).ne' ha.positive.ne', Real.log_pow]
    ring
  rw [abs_le]
  constructor <;> linarith [ha.volume_term_nonneg hb hab, hb.volume_term_nonneg ht hba]

theorem Body.gap_near_parallelepiped (ha : Body A) (hb : Body B) (hp : Parallelepiped A)
    (hc : 0 < c) (hab : A ⊆ B) (hba : B ⊆ c • A) :
    |uniformGap B| ≤ (d : ℝ) * (d + 2 : ℝ) / 2 * Real.log c := by
  simpa only [hp.gap_eq_zero, sub_zero] using ha.gap_between hb hc hab hba

end Stability

/-- Every full-dimensional symmetric convex body on the line is a centered
interval. The proof uses a maximum of its sole coordinate. -/
theorem interval_parallelepiped {A : Set (Point 1)} (h : Body A) : Parallelepiped A := by
  obtain ⟨x, hx, hmax⟩ := h.compact.exists_isMaxOn ⟨0, h.zero_mem⟩
    (continuous_apply (0 : Fin 1)).continuousOn
  have bounds (y : Point 1) (hy : y ∈ A) : -(x 0) ≤ y 0 ∧ y 0 ≤ x 0 := by
    have hl : -y 0 ≤ x 0 := isMaxOn_iff.mp hmax (-y) ((h.symmetric _).mpr hy)
    exact ⟨by linarith, isMaxOn_iff.mp hmax y hy⟩
  have hpos : 0 < x 0 := by
    by_contra! hn
    have hs : A ⊆ {0} := by
      intro y hy
      rw [Set.mem_singleton_iff]
      ext i
      rw [Subsingleton.elim i 0, Pi.zero_apply]
      linarith [(bounds y hy).1, (bounds y hy).2]
    exact (ENNReal.toReal_pos_iff.mp h.positive).1.ne'
      (measure_mono_null hs (measure_singleton _))
  have hc : 0 < 2 * x 0 := by linarith
  have he : A = (2 * x 0) • box 1 := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', box, Set.mem_univ_pi]
    constructor
    · intro hy i
      rw [Set.mem_Icc, Pi.smul_apply, smul_eq_mul, Subsingleton.elim i 0,
        le_inv_mul_iff₀ hc, inv_mul_le_iff₀ hc]
      constructor <;> linarith [(bounds y hy).1, (bounds y hy).2]
    · intro hy
      have hb := hy 0
      rw [Set.mem_Icc, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ hc,
        inv_mul_le_iff₀ hc] at hb
      let t := (2 * x 0)⁻¹ * (y 0 + x 0)
      have ht : 0 ≤ t := (le_inv_mul_iff₀ hc).mpr (by linarith [hb.1])
      have hu : 0 ≤ 1 - t := sub_nonneg.mpr ((inv_mul_le_iff₀ hc).mpr (by linarith [hb.2]))
      have hcmb := h.convex hx ((h.symmetric x).mpr hx) ht hu (by ring)
      have ht' : 2 * x 0 * t = y 0 + x 0 := mul_inv_cancel_left₀ hc.ne' _
      have heq : t • x + (1 - t) • (-x) = y := by
        ext i
        rw [Subsingleton.elim i 0, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.neg_apply,
          smul_eq_mul, smul_eq_mul]
        linarith
      rwa [heq] at hcmb
  rw [he, parallelepiped_dilate_iff hc]
  exact ⟨LinearEquiv.refl ℝ _, Set.image_id _⟩

theorem interval_trap {A : Set (Point 1)} (h : Body A) :
    (detLaw (cube 1)).real (allIn 1 A) = (cube 1).real A ^ 3 :=
  (h.trap_equality_of_parallelepiped (interval_parallelepiped h.inter_box)).trans
    (iid_allIn (cube 1) 3 A)

end Slicing.Trap
