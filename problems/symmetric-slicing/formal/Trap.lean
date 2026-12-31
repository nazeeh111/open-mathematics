import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Andréief's identity and determinant-biased sampling

The samples are the **columns** of a square matrix. In the mixed identity the
only integrability assumptions concern products of one coordinate from each
family of functions. The squared-determinant formula uses the raw second
moment matrix. For a centered probability law this is its covariance.
-/

noncomputable section
open MeasureTheory Equiv
namespace Slicing.Trap

variable {d : ℕ}

section Andreief

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
  (f g : α → Fin d → ℝ)

/-- The j-th sample gives the j-th column. -/
def columns (X : Fin d → α) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => f (X j) i

/-- Each entry is a single integral against the original measure. -/
def mixedMoment : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ x, f x i * g x j ∂μ

local notation "ε " σ:arg => ((Perm.sign σ : ℤ) : ℝ)

private lemma sign_mul_self (σ : Perm (Fin d)) : ε σ * ε σ = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private def term (σ τ : Perm (Fin d)) (X : Fin d → α) : ℝ :=
  ε σ * (ε τ * ∏ i, f (X i) (τ i) * g (X i) (σ i))

omit [MeasurableSpace α] in
private lemma expand (X : Fin d → α) :
    (columns f X).det * (columns g X).det =
      ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin d), term f g σ τ X := by
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [columns, Matrix.of_apply, term, Finset.prod_mul_distrib]
  ac_rfl

variable [SigmaFinite μ]

private lemma term_integrable
    (h : ∀ i j, Integrable (fun x => f x i * g x j) μ)
    (σ τ : Perm (Fin d)) :
    Integrable (term f g σ τ) (Measure.pi (fun _ : Fin d => μ)) := by
  unfold term
  exact ((Integrable.fintype_prod (μ := fun _ : Fin d => μ)
    (f := fun i x => f x (τ i) * g x (σ i))
    (fun i => h (τ i) (σ i))).const_mul (ε τ)).const_mul (ε σ)

private lemma integral_term (σ τ : Perm (Fin d)) :
    (∫ X, term f g σ τ X ∂Measure.pi (fun _ : Fin d => μ)) =
      ε σ * (ε τ * ∏ i, mixedMoment μ f g (τ i) (σ i)) := by
  unfold term
  rw [integral_const_mul, integral_const_mul]
  congr 2
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin d => α)
    (μ := fun _ : Fin d => μ) (fun i x => f x (τ i) * g x (σ i))

/-- Integrability is proved separately since Lean assigns zero to a divergent
Bochner integral. -/
theorem integrable_det_mul_det
    (h : ∀ i j, Integrable (fun x => f x i * g x j) μ) :
    Integrable (fun X => (columns f X).det * (columns g X).det)
      (Measure.pi (fun _ : Fin d => μ)) := by
  simp_rw [expand]
  exact integrable_finsetSum _ fun σ _ =>
    integrable_finsetSum _ fun τ _ => term_integrable μ f g h σ τ

/-- Andréief's integral identity in every finite dimension. -/
theorem andreief
    (h : ∀ i j, Integrable (fun x => f x i * g x j) μ) :
    (∫ X, (columns f X).det * (columns g X).det ∂Measure.pi (fun _ : Fin d => μ)) =
      (Nat.factorial d : ℝ) * (mixedMoment μ f g).det := by
  calc
    _ = ∑ _σ : Perm (Fin d), (mixedMoment μ f g).det := by
      simp_rw [expand]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [integral_finsetSum]
        · simp_rw [integral_term]
          rw [← Finset.mul_sum]
          change ε σ * (∑ τ : Perm (Fin d),
            ε τ * ∏ j, ((mixedMoment μ f g).submatrix id σ) (τ j) j) = _
          rw [← Matrix.det_apply', Matrix.det_permute', ← mul_assoc, sign_mul_self, one_mul]
        · exact fun τ _ => term_integrable μ f g h σ τ
      · exact fun σ _ => integrable_finsetSum _ fun τ _ => term_integrable μ f g h σ τ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end Andreief

/-- A real vector with d coordinates. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- All raw second moments are finite. -/
def HasMoments (μ : Measure (Point d)) : Prop :=
  ∀ i j, Integrable (fun x : Point d => x i * x j) μ

/-- The raw second moment of a measure, without dividing by its mass. -/
def moment (μ : Measure (Point d)) : Matrix (Fin d) (Fin d) ℝ :=
  mixedMoment μ id id

/-- The squared determinant of d ordered column vectors. -/
def weight (X : Fin d → Point d) : ℝ := (columns id X).det ^ 2

variable (μ : Measure (Point d)) [IsFiniteMeasure μ]

theorem integrable_weight (h : HasMoments μ) :
    Integrable weight (Measure.pi (fun _ : Fin d => μ)) := by
  unfold weight
  simpa only [sq] using integrable_det_mul_det μ id id h

theorem integral_weight (h : HasMoments μ) :
    (∫ X, weight X ∂Measure.pi (fun _ : Fin d => μ)) =
      (Nat.factorial d : ℝ) * (moment μ).det := by
  simpa only [weight, sq, moment] using andreief μ id id h

/-- The event that all n ordered samples belong to A. -/
def allIn (n : ℕ) (A : Set (Point d)) : Set (Fin n → Point d) :=
  Set.univ.pi fun _ => A

theorem measurable_allIn {A : Set (Point d)} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (allIn n A) :=
  MeasurableSet.univ_pi (fun _ => hA)

/-- The normalized restriction, for use when A has positive mass. -/
def conditional (A : Set (Point d)) : Measure (Point d) :=
  ProbabilityTheory.cond μ A

theorem conditional_probability {A : Set (Point d)} (hA : 0 < μ.real A) :
    IsProbabilityMeasure (conditional μ A) := by
  exact ProbabilityTheory.cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hA).1.ne'

omit [IsFiniteMeasure μ] in
theorem moment_restrict {A : Set (Point d)} (hA : 0 < μ.real A) :
    moment (μ.restrict A) = μ.real A • moment (conditional μ A) := by
  have hn : moment (conditional μ A) = (μ.real A)⁻¹ • moment (μ.restrict A) := by
    ext i j
    simp only [conditional, ProbabilityTheory.cond, moment, mixedMoment, Matrix.of_apply, integral_smul_measure,
      Matrix.smul_apply, ENNReal.toReal_inv, measureReal_def]
  rw [hn, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]

/-- Bias the d-fold product measure by the squared determinant. The denominator
is positive when the second moment matrix has positive determinant. -/
def detLaw : Measure (Fin d → Point d) :=
  (Measure.pi (fun _ : Fin d => μ)).withDensity
    fun X => ENNReal.ofReal (weight X / ((Nat.factorial d : ℝ) * (moment μ).det))

private lemma factorial_pos_real (n : ℕ) : 0 < (Nat.factorial n : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos n)

theorem detLaw_apply (h : HasMoments μ) (hp : 0 < (moment μ).det)
    (S : Set (Fin d → Point d)) :
    detLaw μ S = ENNReal.ofReal
      ((∫ X in S, weight X ∂Measure.pi (fun _ : Fin d => μ)) /
        ((Nat.factorial d : ℝ) * (moment μ).det)) := by
  rw [detLaw, withDensity_apply', ← integral_div]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrable_weight μ h).restrict.div_const _)
    (Filter.Eventually.of_forall fun X =>
      div_nonneg (sq_nonneg _) (mul_pos (factorial_pos_real d) hp).le)).symm

theorem detLaw_probability (h : HasMoments μ) (hp : 0 < (moment μ).det) :
    IsProbabilityMeasure (detLaw μ) := by
  constructor
  rw [detLaw_apply μ h hp, Measure.restrict_univ, integral_weight μ h,
    div_self (mul_pos (factorial_pos_real d) hp).ne', ENNReal.ofReal_one]

/-- The base law is a probability measure in the sampling application. -/
theorem iid_allIn (n : ℕ) (A : Set (Point d)) :
    (Measure.pi (fun _ : Fin n => μ)).real (allIn n A) = μ.real A ^ n := by
  rw [measureReal_def, allIn, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, measureReal_def]

theorem detLaw_allIn (h : HasMoments μ) (hp : 0 < (moment μ).det) (A : Set (Point d)) :
    (detLaw μ).real (allIn d A) = (moment (μ.restrict A)).det / (moment μ).det := by
  have hw : 0 ≤ weight (d := d) := fun X => sq_nonneg _
  rw [measureReal_def, detLaw_apply μ h hp, ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg hw)
      (mul_pos (factorial_pos_real d) hp).le)]
  rw [allIn, Measure.restrict_pi_pi, integral_weight (μ.restrict A)
    (fun i j => (h i j).restrict), mul_div_mul_left _ _ (factorial_pos_real d).ne']

theorem detLaw_allIn_conditional (h : HasMoments μ) (hp : 0 < (moment μ).det)
    {A : Set (Point d)} (hA : 0 < μ.real A) :
    (detLaw μ).real (allIn d A) =
      (μ.real A ^ d * (moment (conditional μ A)).det) / (moment μ).det := by
  rw [detLaw_allIn μ h hp, moment_restrict μ hA, Matrix.det_smul, Fintype.card_fin]

/-- The power d from the d restricted columns cancels, leaving the square of
the mass. No convexity or symmetry assumption is needed for raw moments. -/
theorem trap_iff (h : HasMoments μ) (hp : 0 < (moment μ).det)
    {A : Set (Point d)} (hA : 0 < μ.real A) :
    (detLaw μ).real (allIn d A) ≤
      (Measure.pi (fun _ : Fin (d + 2) => μ)).real (allIn (d + 2) A) ↔
    (moment (conditional μ A)).det ≤ μ.real A ^ 2 * (moment μ).det := by
  rw [detLaw_allIn_conditional μ h hp hA, iid_allIn, div_le_iff₀ hp,
    pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hA _)]

theorem trap_eq_iff (h : HasMoments μ) (hp : 0 < (moment μ).det)
    {A : Set (Point d)} (hA : 0 < μ.real A) :
    (detLaw μ).real (allIn d A) =
      (Measure.pi (fun _ : Fin (d + 2) => μ)).real (allIn (d + 2) A) ↔
    (moment (conditional μ A)).det = μ.real A ^ 2 * (moment μ).det := by
  rw [detLaw_allIn_conditional μ h hp hA, iid_allIn, div_eq_iff hp.ne',
    pow_add, mul_assoc, mul_right_inj' (pow_pos hA _).ne']

theorem trap_violation_iff (h : HasMoments μ) (hp : 0 < (moment μ).det)
    {A : Set (Point d)} (hA : 0 < μ.real A) :
    (Measure.pi (fun _ : Fin (d + 2) => μ)).real (allIn (d + 2) A) <
      (detLaw μ).real (allIn d A) ↔
    μ.real A ^ 2 * (moment μ).det < (moment (conditional μ A)).det := by
  rw [← not_le, ← not_le, trap_iff μ h hp hA]

theorem null_trap (hd : 0 < d) {A : Set (Point d)} (hA : μ A = 0) :
    detLaw μ (allIn d A) = 0 ∧
    Measure.pi (fun _ : Fin (d + 2) => μ) (allIn (d + 2) A) = 0 := by
  have hiid (n : ℕ) (hn : 0 < n) :
      Measure.pi (fun _ : Fin n => μ) (allIn n A) = 0 := by
    rw [allIn, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hA, zero_pow hn.ne']
  exact ⟨withDensity_absolutelyContinuous _ _ (hiid d hd), hiid _ (by omega)⟩

section Cube

/-- One side of the centered unit-volume cube, with its restricted Lebesgue measure. -/
def side : Measure ℝ := volume.restrict (Set.Icc (-(1 / 2)) (1 / 2))

instance side_probability : IsProbabilityMeasure side := by
  constructor
  rw [side, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- The centered cube with side length one. -/
def box (d : ℕ) : Set (Point d) :=
  Set.univ.pi fun _ => Set.Icc (-(1 / 2)) (1 / 2)

/-- Independent uniform coordinates on the centered cube. -/
def cube (d : ℕ) : Measure (Point d) := Measure.pi (fun _ : Fin d => side)

instance cube_probability (d : ℕ) : IsProbabilityMeasure (cube d) := by
  unfold cube
  infer_instance

theorem cube_eq (d : ℕ) : cube d = volume.restrict (box d) :=
  (Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ))
    (fun _ => Set.Icc (-(1 / 2)) (1 / 2))).symm

theorem cube_hasMoments (d : ℕ) : HasMoments (cube d) := by
  intro i j
  rw [cube_eq]
  exact ((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem side_pow (n : ℕ) :
    (∫ x, x ^ n ∂side) = (((1 / 2 : ℝ) ^ (n + 1) - (-(1 / 2 : ℝ)) ^ (n + 1)) / (n + 1)) := by
  rw [side, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), integral_pow]

theorem side_mean : (∫ x, x ∂side) = 0 := by
  have h := side_pow 1
  norm_num at h
  exact h

theorem side_second : (∫ x, x * x ∂side) = 1 / 12 := by
  rw [show (fun x : ℝ => x * x) = (fun x => x ^ 2) by ext x; exact (sq x).symm, side_pow]
  norm_num

private def factors (i j k : Fin d) (x : ℝ) : ℝ :=
  (if k = i then x else 1) * (if k = j then x else 1)

private lemma factorize (i j : Fin d) :
    moment (cube d) i j = ∏ k, ∫ x, factors i j k x ∂side := by
  have h (X : Point d) : X i * X j = ∏ k, factors i j k (X k) := by
    unfold factors
    rw [Finset.prod_mul_distrib]
    simp
  change (∫ X : Point d, X i * X j ∂cube d) = _
  simp_rw [h]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin d => ℝ)
    (μ := fun _ : Fin d => side) (factors i j)

theorem moment_cube (d : ℕ) :
    moment (cube d) = Matrix.diagonal (fun _ => (1 / 12 : ℝ)) := by
  ext i j
  rw [factorize]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [factors] using side_second
    · intro k _ hk
      simp [factors, hk]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [factors, hij] using side_mean

theorem det_moment_cube (d : ℕ) : (moment (cube d)).det = (1 / 12 : ℝ) ^ d := by
  rw [moment_cube, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem det_cube_pos (d : ℕ) : 0 < (moment (cube d)).det := by
  rw [det_moment_cube]
  exact pow_pos (by norm_num) _

instance detCube_probability (d : ℕ) : IsProbabilityMeasure (detLaw (cube d)) :=
  detLaw_probability (cube d) (cube_hasMoments d) (det_cube_pos d)

theorem cube_integral_weight (d : ℕ) :
    (∫ X, weight X ∂Measure.pi (fun _ : Fin d => cube d)) =
      (Nat.factorial d : ℝ) * (1 / 12 : ℝ) ^ d := by
  rw [integral_weight (cube d) (cube_hasMoments d), det_moment_cube]

end Cube

section Symmetry

private theorem restrict_neg {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableNeg E] (ν : Measure E) [ν.IsNegInvariant] {A : Set E}
    (hA : ∀ x, -x ∈ A ↔ x ∈ A) : (ν.restrict A).IsNegInvariant := by
  have he : Neg.neg ⁻¹' A = A := Set.ext hA
  constructor
  rw [Measure.neg_def]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  simpa only [Set.preimage_inter, he] using ν.measure_preimage_neg (s ∩ A)

instance side_neg : side.IsNegInvariant := by
  unfold side
  apply restrict_neg
  intro x
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨hl, hu⟩ <;>
    exact ⟨by simpa using neg_le_neg hu, by simpa using neg_le_neg hl⟩

instance cube_neg (d : ℕ) : (cube d).IsNegInvariant := by
  unfold cube
  infer_instance

/-- The matrix of covariances of the coordinate projections. -/
def covariance (ν : Measure (Point d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    ProbabilityTheory.covariance (fun x => x i) (fun x => x j) ν

omit [IsFiniteMeasure μ] in
theorem conditional_mean [μ.IsNegInvariant] {A : Set (Point d)}
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (i : Fin d) :
    (∫ x, x i ∂conditional μ A) = 0 := by
  have := restrict_neg μ hs
  have hn := integral_neg_eq_self (fun x : Point d => x i) (μ.restrict A)
  simp only [Pi.neg_apply, integral_neg] at hn
  rw [conditional, ProbabilityTheory.cond, integral_smul_measure, eq_zero_of_neg_eq hn, smul_zero]

omit [IsFiniteMeasure μ] in
theorem conditional_covariance [μ.IsNegInvariant] {A : Set (Point d)}
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) :
    covariance (conditional μ A) = moment (conditional μ A) := by
  ext i j
  simp only [covariance, ProbabilityTheory.covariance, moment, mixedMoment, Matrix.of_apply,
    id_eq, conditional_mean μ hs, sub_zero]

theorem cube_conditional_moments {A : Set (Point d)} (hp : 0 < (cube d).real A) :
    HasMoments (conditional (cube d) A) := by
  have hn : cube d A ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  intro i j
  exact (cube_hasMoments d i j).restrict.smul_measure (ENNReal.inv_ne_top.mpr hn)

theorem cube_conditional_integrable {A : Set (Point d)} (hp : 0 < (cube d).real A)
    (i : Fin d) : Integrable (fun x => x i) (conditional (cube d) A) := by
  have hn : cube d A ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have h : Integrable (fun x => x i) (cube d) := by
    rw [cube_eq]
    exact (continuous_apply i).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  exact h.restrict.smul_measure (ENNReal.inv_ne_top.mpr hn)

theorem cube_mass {A : Set (Point d)} (hm : MeasurableSet A) :
    (cube d).real A = volume.real (A ∩ box d) := by
  rw [cube_eq, measureReal_def, Measure.restrict_apply hm, measureReal_def]

theorem cube_conditional {A : Set (Point d)} (hm : MeasurableSet A) :
    conditional (cube d) A = ProbabilityTheory.cond volume (A ∩ box d) := by
  simp only [conditional, cube_eq, ProbabilityTheory.cond, Measure.restrict_apply hm,
    Measure.restrict_restrict hm]

/-- For a symmetric measurable trap A, the covariance and mass belong to the
intersection with the cube. The theorem does not assert either inequality. -/
theorem cube_trap_iff {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) :
    (detLaw (cube d)).real (allIn d A) ≤
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) ↔
    (covariance (ProbabilityTheory.cond volume (A ∩ box d))).det ≤
      volume.real (A ∩ box d) ^ 2 * (1 / 12 : ℝ) ^ d := by
  rw [trap_iff (cube d) (cube_hasMoments d) (det_cube_pos d) hp, det_moment_cube,
    ← cube_conditional hm, conditional_covariance (cube d) hs, cube_mass hm]

theorem cube_trap_eq_iff {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) :
    (detLaw (cube d)).real (allIn d A) =
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) ↔
    (covariance (ProbabilityTheory.cond volume (A ∩ box d))).det =
      volume.real (A ∩ box d) ^ 2 * (1 / 12 : ℝ) ^ d := by
  rw [trap_eq_iff (cube d) (cube_hasMoments d) (det_cube_pos d) hp, det_moment_cube,
    ← cube_conditional hm, conditional_covariance (cube d) hs, cube_mass hm]

end Symmetry

/-- Exact ratio to the independent sampling benchmark, before taking logarithms. -/
theorem trap_ratio (h : HasMoments μ) (hp : 0 < (moment μ).det)
    {A : Set (Point d)} (hA : 0 < μ.real A) :
    (detLaw μ).real (allIn d A) /
      (Measure.pi (fun _ : Fin (d + 2) => μ)).real (allIn (d + 2) A) =
    (moment (conditional μ A)).det / (μ.real A ^ 2 * (moment μ).det) := by
  rw [detLaw_allIn_conditional μ h hp hA, iid_allIn, pow_add, div_right_comm,
    mul_div_mul_left _ _ (pow_pos hA d).ne', div_div]


section Definiteness

private lemma expand_square (v x : Point d) :
    (dotProduct v x) ^ 2 = ∑ i, ∑ j, v i * (x i * x j * v j) := by
  rw [sq, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

variable (ν : Measure (Point d))

private lemma integrable_square (h : HasMoments ν) (v : Point d) :
    Integrable (fun x => (dotProduct v x) ^ 2) ν := by
  simp_rw [expand_square]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((h i j).mul_const (v j)).const_mul (v i)

theorem integral_square (h : HasMoments ν) (v : Point d) :
    (∫ x, (dotProduct v x) ^ 2 ∂ν) = dotProduct v ((moment ν).mulVec v) := by
  simp_rw [expand_square]
  rw [integral_finsetSum]
  · unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_mul_const]
      rfl
    · exact fun j _ => ((h i j).mul_const (v j)).const_mul (v i)
  · exact fun i _ => integrable_finsetSum _ fun j _ =>
      ((h i j).mul_const (v j)).const_mul (v i)

/-- Absolute continuity rules out every proper linear hyperplane, so the
quadratic form of the raw second moment is strictly positive off zero. -/
theorem moment_posDef [IsProbabilityMeasure ν] (hac : ν ≪ volume) (h : HasMoments ν) :
    (moment ν).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, moment, mixedMoment, Matrix.of_apply,
      id_eq, mul_comm]
  · intro v hv
    rw [star_trivial, ← integral_square ν h]
    let L : Point d →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ v
    have hk : LinearMap.ker L ≠ ⊤ := by
      intro he
      have hvk : v ∈ LinearMap.ker L := by rw [he]; exact Submodule.mem_top
      apply hv
      exact dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hvk)
    have hz := hac (Measure.addHaar_submodule (volume : Measure (Point d)) _ hk)
    have he : Function.support (fun x : Point d => (dotProduct v x) ^ 2) =
        (LinearMap.ker L : Set (Point d))ᶜ := by
      ext x
      simp only [Function.mem_support, Set.mem_compl_iff, SetLike.mem_coe, LinearMap.mem_ker]
      change (dotProduct v x) ^ 2 ≠ 0 ↔ dotProduct v x ≠ 0
      simp
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (integrable_square ν h v),
      he, (prob_compl_eq_one_iff₀ (NullMeasurableSet.of_null hz)).2 hz]
    exact zero_lt_one

theorem cube_conditional_posDef {A : Set (Point d)} (hp : 0 < (cube d).real A) :
    (moment (conditional (cube d) A)).PosDef := by
  have := conditional_probability (cube d) hp
  have hac : cube d ≪ volume := by rw [cube_eq]; exact Measure.restrict_le_self.absolutelyContinuous
  exact moment_posDef _ (ProbabilityTheory.cond_absolutelyContinuous.trans hac)
    (cube_conditional_moments hp)

theorem covariance_inter_pos {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) :
    0 < (covariance (ProbabilityTheory.cond volume (A ∩ box d))).det := by
  rw [← cube_conditional hm, conditional_covariance (cube d) hs]
  exact (cube_conditional_posDef hp).det_pos

end Definiteness

/-- Uniform density on B, extended by zero outside B. -/
def uniformDensity (B : Set (Point d)) : Point d → ℝ :=
  B.indicator fun _ => (volume.real B)⁻¹

/-- Differential entropy, using Lebesgue measure and natural logarithms. -/
def shannon (f : Point d → ℝ) : ℝ := -(∫ x, f x * Real.log (f x))

theorem uniform_density_law {B : Set (Point d)} (hm : MeasurableSet B) (hp : 0 < volume.real B) :
    volume.withDensity (fun x => ENNReal.ofReal (uniformDensity B x)) =
    ProbabilityTheory.cond volume B := by
  have he : (fun x => ENNReal.ofReal (uniformDensity B x)) =
      B.indicator (fun _ => ENNReal.ofReal (volume.real B)⁻¹) := by
    ext x
    by_cases hx : x ∈ B <;> simp [uniformDensity, hx]
  rw [he, withDensity_indicator hm, withDensity_const, ENNReal.ofReal_inv_of_pos hp,
    measureReal_def, ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hp).2.ne,
    ProbabilityTheory.cond]

private lemma density_log (B : Set (Point d)) :
    (fun x => uniformDensity B x * Real.log (uniformDensity B x)) =
    B.indicator (fun _ => (volume.real B)⁻¹ * Real.log (volume.real B)⁻¹) := by
  ext x
  by_cases hx : x ∈ B <;> simp [uniformDensity, hx]

theorem integrable_density_log {B : Set (Point d)} (hm : MeasurableSet B)
    (hp : 0 < volume.real B) :
    Integrable (fun x => uniformDensity B x * Real.log (uniformDensity B x)) volume := by
  rw [density_log, integrable_indicator_iff hm]
  exact integrableOn_const (ENNReal.toReal_pos_iff.mp hp).2.ne

theorem shannon_uniform {B : Set (Point d)} (hm : MeasurableSet B) (hp : 0 < volume.real B) :
    shannon (uniformDensity B) = Real.log (volume.real B) := by
  rw [shannon, density_log, integral_indicator hm, setIntegral_const, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul, Real.log_inv, neg_neg]

/-- The entropy gap of a uniform law on B. -/
def uniformGap (B : Set (Point d)) : ℝ :=
  shannon (uniformDensity B) -
    Real.log (covariance (ProbabilityTheory.cond volume B)).det / 2 -
    (d : ℝ) * Real.log 12 / 2

private lemma ratio_exp (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (n : ℕ) :
    c / (p ^ 2 * (1 / 12 : ℝ) ^ n) =
      Real.exp (-2 * (Real.log p - Real.log c / 2 - (n : ℝ) * Real.log 12 / 2)) := by
  have ha : 0 < (1 / 12 : ℝ) ^ n := pow_pos (by norm_num) _
  have hb := mul_pos (pow_pos hp 2) ha
  apply (Real.exp_log (div_pos hc hb)).symm.trans
  congr 1
  rw [Real.log_div hc.ne' hb.ne', Real.log_mul (pow_pos hp 2).ne' ha.ne',
    Real.log_pow, Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  push_cast
  ring

theorem measurable_box (d : ℕ) : MeasurableSet (box d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

/-- The trapping ratio is exactly the exponential of minus twice the uniform
entropy gap on the intersection. This identity makes no conjectural assumption. -/
theorem cube_trap_ratio_exp {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) :
    (detLaw (cube d)).real (allIn d A) /
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) =
      Real.exp (-2 * uniformGap (A ∩ box d)) := by
  have hv : 0 < volume.real (A ∩ box d) := (cube_mass hm) ▸ hp
  have hc := covariance_inter_pos hm hs hp
  rw [trap_ratio (cube d) (cube_hasMoments d) (det_cube_pos d) hp,
    ← conditional_covariance (cube d) hs, cube_conditional hm, cube_mass hm,
    det_moment_cube, uniformGap, shannon_uniform (hm.inter (measurable_box d)) hv]
  exact ratio_exp _ _ hv hc d

theorem cube_trap_gap_iff {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) :
    (detLaw (cube d)).real (allIn d A) ≤
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) ↔
    0 ≤ uniformGap (A ∩ box d) := by
  have hi : 0 < (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) := by
    rw [iid_allIn]; exact pow_pos hp _
  rw [← div_le_one hi, cube_trap_ratio_exp hm hs hp, Real.exp_le_one_iff]
  constructor <;> intro h <;> linarith

theorem cube_trap_gap_eq_iff {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) :
    (detLaw (cube d)).real (allIn d A) =
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) ↔
    uniformGap (A ∩ box d) = 0 := by
  have hi : 0 < (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) := by
    rw [iid_allIn]; exact pow_pos hp _
  rw [← div_eq_one_iff_eq hi.ne', cube_trap_ratio_exp hm hs hp, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- An exact threshold version of the probability comparison. -/
theorem cube_trap_threshold {A : Set (Point d)} (hm : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (cube d).real A) (r : ℝ) :
    Real.exp (-2 * r) * (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A)
      ≤ (detLaw (cube d)).real (allIn d A) ↔ uniformGap (A ∩ box d) ≤ r := by
  have hi : 0 < (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) A) := by
    rw [iid_allIn]
    exact pow_pos hp _
  rw [← le_div_iff₀ hi, cube_trap_ratio_exp hm hs hp, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

end Slicing.Trap
