import TrapScale
import Mathlib.Analysis.Convex.Combination

/-! The two additional points can be witnessed by a positive-probability
event under the ordinary product probability.  They are drawn independently
in the same cube as the first d points. -/
noncomputable section
open MeasureTheory
namespace Slicing.Trap
variable {d : ℕ}

abbrev Sample (d : ℕ) := Fin d → Point d
abbrev Trial (d : ℕ) := Sample d × Point d × Point d

/-- The coefficient crosspolytope. -/
def cross (d : ℕ) : Set (Point d) := {a | ∑ i, |a i| ≤ 1}

theorem cross_compact (d : ℕ) : IsCompact (cross d) := by
  have hc : IsClosed (cross d) :=
    isClosed_le (by fun_prop : Continuous fun a : Point d => ∑ i, |a i|) continuous_const
  apply (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset hc
  intro a ha
  apply Set.mem_univ_pi.mpr
  intro i
  exact abs_le.mp (le_trans (Finset.single_le_sum (f := fun j => |a j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) ha)

theorem cross_positive (d : ℕ) : 0 < volume.real (cross d) := by
  have ho : IsOpen {a : Point d | ∑ i, |a i| < 1} :=
    isOpen_lt (by fun_prop : Continuous fun a : Point d => ∑ i, |a i|) continuous_const
  have hz : (0 : Point d) ∈ {a : Point d | ∑ i, |a i| < 1} := by simp
  have hin : (0 : Point d) ∈ interior (cross d) :=
    interior_maximal (show {a : Point d | ∑ i, |a i| < 1} ⊆ cross d from by
      intro a h
      change (∑ i, |a i|) < (1 : ℝ) at h
      change (∑ i, |a i|) ≤ (1 : ℝ)
      exact h.le) ho hz
  exact ENNReal.toReal_pos_iff.mpr ⟨Measure.measure_pos_of_nonempty_interior volume
    ⟨0,hin⟩, (cross_compact d).measure_lt_top⟩

def spanSet (X : Sample d) : Set (Point d) :=
  (columns id X).toLin' '' cross d

theorem basis_apply (X : Sample d) (a : Point d) :
    (columns id X).toLin' a = ∑ i, a i • X i := by
  ext j
  change (∑ i, X i j * a i) = _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem span_compact (X : Sample d) : IsCompact (spanSet X) :=
  (cross_compact d).image ((columns id X).toLin').continuous_of_finiteDimensional

theorem Body.span_subset {K : Set (Point d)} (h : Body K)
    {X : Sample d} (hX : X ∈ allIn d K) : spanSet X ⊆ K := by
  rintro _ ⟨a,ha,rfl⟩
  rw [basis_apply]
  let z : Fin d → Point d := fun i => if 0 ≤ a i then X i else -X i
  have hz (i : Fin d) (_ : i ∈ Finset.univ) : z i ∈ K := by
    have hXi : X i ∈ K := Set.mem_univ_pi.mp hX i
    dsimp [z]
    split
    · exact hXi
    · exact (h.symmetric _).mpr hXi
  have he : ∑ i, a i • X i = ∑ i, |a i| • z i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [z]
    split
    · rename_i hp
      rw [abs_of_nonneg hp]
    · rename_i hn
      rw [abs_of_neg (lt_of_not_ge hn), neg_smul, smul_neg, neg_neg]
  rw [he]
  have hn : ∀ i ∈ Finset.univ, 0 ≤ |a i| := fun _ _ => abs_nonneg _
  rcases (Finset.sum_nonneg hn).eq_or_lt with ht | ht
  · rw [Finset.sum_eq_zero fun i hi => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hn).mp ht.symm i hi, zero_smul]]
    exact h.zero_mem
  have hm := h.convex.centerMass_mem hn ht hz
  have he' := h.convex.smul_mem_of_zero_mem h.zero_mem hm
    (show (∑ i, |a i|) ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.le, ha⟩)
  simpa only [Finset.centerMass, smul_inv_smul₀ ht.ne'] using he'

theorem span_mass {X : Sample d} (hX : X ∈ allIn d (box d)) :
    (cube d).real (spanSet X) = |(columns id X).det| * volume.real (cross d) := by
  rw [cube_mass (span_compact X).measurableSet, Set.inter_eq_self_of_subset_left
    ((box_body d).span_subset hX)]
  rw [spanSet, measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), LinearMap.det_toLin', measureReal_def]

def firstLaw (d : ℕ) : Measure (Sample d) := Measure.pi fun _ : Fin d => cube d

instance (d : ℕ) : IsProbabilityMeasure (firstLaw d) := by unfold firstLaw; infer_instance

def twoMore (d : ℕ) : Measure (Point d × Point d) := (cube d).prod (cube d)

instance (d : ℕ) : IsProbabilityMeasure (twoMore d) := by unfold twoMore; infer_instance

def experiment (d : ℕ) : Measure (Trial d) := (firstLaw d).prod (twoMore d)

/-- Both additional independent points lie in the symmetric convex hull. -/
def witnessed (d : ℕ) : Set (Trial d) :=
  {w | w.1 ∈ allIn d (box d) ∧ w.2.1 ∈ spanSet w.1 ∧ w.2.2 ∈ spanSet w.1}

theorem witnessed_measurable (d : ℕ) : MeasurableSet (witnessed d) := by
  let F : Trial d → Trial d := fun w =>
    (w.1,(columns id w.1).toLin' w.2.1,(columns id w.1).toLin' w.2.2)
  have hF : Continuous F := by
    simp only [F, basis_apply]
    fun_prop
  have hh : witnessed d = F '' ((allIn d (box d)) ×ˢ (cross d ×ˢ cross d)) := by
    ext ⟨X,y,z⟩
    change (X ∈ allIn d (box d) ∧ y ∈ spanSet X ∧ z ∈ spanSet X) ↔ _
    constructor
    · rintro ⟨hx,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
      exact ⟨(X,a,b),⟨hx,ha,hb⟩,rfl⟩
    · rintro ⟨⟨U,a,b⟩,⟨hU,ha,hb⟩,h⟩
      change (U,(columns id U).toLin' a,(columns id U).toLin' b) = (X,y,z) at h
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right (fun e => Prod.mk.inj e)
      exact ⟨hU,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  rw [hh]
  have hu : IsCompact (allIn d (box d)) := isCompact_univ_pi (fun _ => box_compact d)
  exact ((hu.prod ((cross_compact d).prod (cross_compact d))).image hF).measurableSet

theorem first_ae (d : ℕ) : ∀ᵐ X ∂firstLaw d, X ∈ allIn d (box d) := by
  unfold firstLaw
  rw [cube_eq, ← Measure.restrict_pi_pi]
  exact ae_restrict_mem (measurable_allIn (measurable_box d) d)

def witnessMass (d : ℕ) : ℝ :=
  ((d.factorial : ℝ) * (moment (cube d)).det) * (volume.real (cross d))^2

theorem witnessMass_pos (d : ℕ) : 0 < witnessMass d :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (det_cube_pos d))
    (pow_pos (cross_positive d) 2)

/-- The first d points conditional on the two-witness event have the
determinantal law, for every measurable set of ordered samples. -/
theorem witnessed_law {S : Set (Sample d)} (hS : MeasurableSet S) :
    (experiment d).real (witnessed d ∩ Prod.fst ⁻¹' S) =
      witnessMass d * (detLaw (cube d)).real S := by
  let A := witnessed d ∩ Prod.fst ⁻¹' S
  have hA : MeasurableSet A := (witnessed_measurable d).inter (measurable_fst hS)
  have hi : Integrable (A.indicator (1 : Trial d → ℝ)) (experiment d) :=
    (integrable_const (μ := (firstLaw d).prod (twoMore d)) (1 : ℝ)).indicator hA
  have hh : (experiment d).real A =
      (∫ X in S, weight X ∂firstLaw d) * (volume.real (cross d))^2 := by
    rw [← integral_indicator_one hA, experiment, integral_prod _ hi,
      ← integral_mul_const, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [first_ae d] with X hX
    by_cases hx : X ∈ S
    · have he : (fun y => A.indicator (1 : Trial d → ℝ) (X,y)) =
          (spanSet X ×ˢ spanSet X).indicator (1 : Point d × Point d → ℝ) := by
        ext y
        have hm : (X,y) ∈ A ↔ y ∈ spanSet X ×ˢ spanSet X := by
          change ((X ∈ allIn d (box d) ∧ y.1 ∈ spanSet X ∧ y.2 ∈ spanSet X) ∧
            X ∈ S) ↔ (y.1 ∈ spanSet X ∧ y.2 ∈ spanSet X)
          simp [hX, hx]
        classical
        simp only [Set.indicator, hm, Pi.one_apply]
      rw [he, integral_indicator_one ((span_compact X).measurableSet.prod
        (span_compact X).measurableSet), Set.indicator_of_mem hx, twoMore,
        measureReal_prod_prod, span_mass hX]
      unfold weight
      rw [← sq, mul_pow, sq_abs]
    · simp [Set.indicator, A, hx]
  have hp := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d) : (0 : ℝ) < d.factorial)
    (det_cube_pos d)
  have hw : 0 ≤ weight (d := d) := fun X => sq_nonneg _
  rw [hh, witnessMass, measureReal_def (detLaw (cube d)), detLaw_apply (cube d)
    (cube_hasMoments d) (det_cube_pos d) S, ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg hw) hp.le)]
  unfold firstLaw
  rw [mul_right_comm _ (volume.real (cross d) ^ 2), mul_div_cancel₀ _ hp.ne']

theorem witnessed_prob (d : ℕ) : (experiment d).real (witnessed d) = witnessMass d := by
  simpa using witnessed_law (d := d) MeasurableSet.univ

theorem witnessed_conditional {S : Set (Sample d)} (hS : MeasurableSet S) :
    (experiment d).real (witnessed d ∩ Prod.fst ⁻¹' S) /
      (experiment d).real (witnessed d) = (detLaw (cube d)).real S := by
  rw [witnessed_law hS, witnessed_prob, mul_comm, mul_div_cancel_right₀ _ (witnessMass_pos d).ne']

theorem Body.witnessed_trap {K : Set (Point d)} (h : Body K) :
    (experiment d).real (witnessed d ∩ (allIn d K ×ˢ K ×ˢ K)) /
      (experiment d).real (witnessed d) = (detLaw (cube d)).real (allIn d K) := by
  have he : witnessed d ∩ (allIn d K ×ˢ K ×ˢ K) =
      witnessed d ∩ Prod.fst ⁻¹' allIn d K := by
    ext w
    constructor
    · exact fun hw => ⟨hw.1,hw.2.1⟩
    · intro hw
      have hs := h.span_subset (X := w.1) hw.2
      exact ⟨hw.1,hw.2,hs hw.1.2.1,hs hw.1.2.2⟩
  rw [he]
  exact witnessed_conditional (measurable_allIn h.measurable d)

end Slicing.Trap
