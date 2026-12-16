import Prophet58.DualProduct
import Prophet58.MomentLoss
import Prophet58.MomentData

/-! The loss estimate at the separate infimum over input laws.
The unconditional reward inequality leaves the deletion cost explicit. -/
namespace Prophet58
noncomputable section

namespace Moment
variable {k m : ℕ}

theorem verified_bound (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) (C : Calibration k m) :
    estimate (k+1) (m+2) < deficit C.t :=
  estimate_bound Jet.checked hk hm C

/-- One calibration serves every law at the shorter horizon. -/
theorem deletion (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) :
    ∃ C : Calibration k m, ∀ L : Law,
      ((m:ℝ)+2)*val (k+1) (k+m+3)*prophet L (k+m+2) (k+1) +
        mean L * (estimate (k+1) (m+2) - cost (m+2) C.t)
        < (m+2:ℝ)*online L (k+m+2) (k+1) := by
  obtain ⟨C⟩ := calibration k m
  refine ⟨C, fun L => lt_of_lt_of_le ?_ (Dual.comparison L C)⟩
  have h := mul_lt_mul_of_pos_left (verified_bound hk hm C) (show 0 < mean L from L.positive)
  linarith only [h]

end Moment
namespace IID
variable {k N : ℕ}

theorem moment_loss (hk : 4 ≤ k) (hn : k+4 ≤ N) :
    Moment.estimate k ((N:ℝ)-k) < k*(1-ratioInf k N) :=
  Moment.original_loss Moment.Jet.checked hk hn

theorem moment_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 4 ≤ k) (hn : k+4 ≤ N) :
    Moment.estimate k ((N:ℝ)-k) < k*(1-seededValue ν k N) := by
  rw [seeded_original]
  exact moment_loss hk hn

end IID
end
end Prophet58
