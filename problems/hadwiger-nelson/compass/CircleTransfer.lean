import CompassDomain
import CompassTransfer.Geometry.PlaneColoring.BorelTransfer
import OAI.Geometry.PlaneColoring.Transfer.StationaryLabelField

/-!
# From a labelling of the constructible plane to a stationary law

The proof of constructible_law adapts the lattice covariance argument
of OpenAI's StationaryLabelField.lean, family 158, Apache 2.0.
The domain in the transferred label field is the square-root closure
used in Sergi Galán's constructible-field patch. We prove membership
of lattice vectors directly. The law and its obstruction are unchanged.
-/
noncomputable section
open _root_.MeasureTheory Filter _root_.Topology Set
open OAI.Geometry.PlaneColoring OAI.Geometry.PlaneColoring.Transfer
open CompassTransfer.PlaneFiveColor.LabelModel CompassTransfer.PlaneFiveColor.Spectral
open CompassTransfer.EuclideanFiveColor CompassTransfer.EuclideanFiveColor.ContinuousVectors

namespace PlaneSix.FromCircles

private def site (z : Site) : E := ⟨Site.vec z, by
  have h : Site.vec z = (3 : ℂ) * z.1 + (3 : ℂ) * z.2 * Complex.I := by
    apply Complex.ext <;> simp [Site.vec]
  rw [h]
  have three : (3 : ℂ) ∈ E := by exact_mod_cast E.natCast_mem 3
  exact add_mem (mul_mem three (E.intCast_mem _))
    (mul_mem (mul_mem three (E.intCast_mem _)) E_I_mem)⟩

/-- The field also has lattice covariance, inherited from its L² orbit. -/
lemma constructible_law (ω : Space 6) : Cover.HasLaw := by
  obtain ⟨H, hm, hr⟩ := exists_measurable_label_representative 6 ω
  let C (a) (x) := positiveSelect H (x,a)
  refine law_from_ae_field (C := C) (measure 6 ω) (fun z => trans 6 (site z)) ?_ ?_
    (fun z => trans_preserving 6 ω (site z))
    ((positiveSelect_measurable H hm).comp (measurable_snd.prodMk measurable_fst)) ?_ ?_
  · intro z w a
    have h : site (z+w) = site z + site w := Subtype.ext (map_add Site.vec z w)
    rw [trans_add, h]
  · intro a
    have h : site 0 = 0 := Subtype.ext (map_zero Site.vec)
    rw [h, trans_zero]
  · intro x t
    let u : Circle := ⟨step t, by change dist _ 0 = _; rw [dist_zero_right, norm_step]⟩
    exact ae_positiveSelect_ne hr.sum_eq_one_ae (hr.mul_eq_zero_ae x u)
  · intro z x
    have he : ∀ᵐ a ∂measure 6 ω, ∀ i,
        H i (x, trans 6 (site z) a) = H i (x + Site.vec z,a) := by
      apply ae_all_iff.mpr
      intro i
      have hT := trans_preserving 6 ω (site z)
      have h := Lp.coeFn_compMeasurePreserving (fieldVector 6 ω i x) hT
      rw [← op_apply, fieldVector, CompassTransfer.Geometry.PlaneColoring.op_orbitExtension _ (projected_continuous 6 ω i)] at h
      filter_upwards [hT.quasiMeasurePreserving.ae (hr i x), hr i (x + Site.vec z), h]
        with a ha hb he
      rw [ha, hb]
      exact congrArg Complex.re he.symm
    filter_upwards [he] with a ha
    apply positiveSelect_eq_of_support_eq
    simp only [positiveSupport, ha]

theorem from_no_law (h : ¬Cover.HasLaw) :
    ∃ n, ∀ m ≥ n, (UnitCompass.roundGraph m).chromaticNumber = 7 := by
  apply UnitCompass.eventual_of_domain
  intro c
  by_contra! good
  exact h (constructible_law ⟨c,good⟩)

#print axioms constructible_law
#print axioms from_no_law
end PlaneSix.FromCircles
