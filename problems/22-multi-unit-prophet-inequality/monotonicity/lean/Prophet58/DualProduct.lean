import Prophet58.DualExact

/-! One longer tree, fixed before the shorter law and the seed space,
bounds the two sides in the original product experiment. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory

theorem dual_every_law (k m : ℕ) :
    ∃ C : Calibration k m, ∀ (L : Law) (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν],
      ((m:ℝ)+2)*seededValue ν (k+1) (k+m+3) *
          (∫ w, sSup (topKSums w (k+1)) ∂draws L (k+m+2)) +
        mean L*((k:ℝ)+1)*(1-seededValue ν (k+1) (k+m+3)) ≤
        Dual.intermediate L k m C.t ∧
      Dual.intermediate L k m C.t ≤
        ((m:ℝ)+2)*sSup (seededRewards ν L (k+m+2) (k+1)) +
          mean L * cost (m+2) C.t := by
  obtain ⟨C,h⟩ := Dual.all_laws k m
  refine ⟨C,?_⟩
  intro L Ω _ ν _
  rw [seeded_original,original (by omega : k+1 ≤ k+m+3),
      original_prophet L (by omega : k+1 ≤ k+m+2),
      (seeded_optimal ν L (k+m+2) (k+1)).csSup_eq,
      mul_assoc (mean L) ((k:ℝ)+1),← C.exact_deficit]
  exact (h L).2

end
end Prophet58.IID
