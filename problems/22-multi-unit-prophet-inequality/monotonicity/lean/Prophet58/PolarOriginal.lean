import Prophet58.PolarValue
import Prophet58.Calibrated
import Prophet58.Seed

/-! One calibration at the longer infimum works for every system of
nonnegative charges, and for every law used at the shorter horizon. -/
namespace Prophet58.Polar
noncomputable section
open MeasureTheory

def gain {k m : ℕ} (C : Calibration k m) (G : Charge C.p) (r : ℝ) :=
  (k+1:ℝ)*(1-r) - sSup (G.lines m (k+1) (m+2) (m+2:ℝ)) - sumFee G.price C.t

theorem gain_le {k m : ℕ} (C : Calibration k m) (G : Charge C.p) :
    gain C G (val (k+1) (k+m+3)) ≤ deficit C.t - cost (m+2) C.t := by
  have h := G.tree_le C.support.2.le C.fit C.valid
  unfold gain
  rw [← G.dual m (k+1) (m+2) C.support.1.le C.support.2.le (by positivity) le_rfl]
  linarith only [h,C.exact_deficit]

theorem original (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    ∃ C : Calibration k m, ∀ G : Charge C.p,
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * gain C G r ≤ (m+2:ℝ)*sSup (IID.rewards L (k+m+2) (k+1))) ∧
      (let z := gain C G r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2)) := by
  rw [IID.original (show k+1 ≤ k+m+3 by omega),IID.original (show k+1 ≤ k+m+2 by omega)]
  obtain ⟨C⟩ := calibration k m
  refine ⟨C,fun G => ?_⟩
  have h := gain_le C G
  constructor
  · intro L
    rw [IID.original_prophet L (by omega),(IID.optimal L (k+m+2) (k+1)).csSup_eq]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h L.positive.le)).trans (C.reward L)
  · exact (add_le_add le_rfl (min_le_min (div_le_div_of_nonneg_right h (by positivity))
      (div_le_div_of_nonneg_right h (by positivity)))).trans C.comparison

theorem seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    let r := IID.seededValue ν (k+1) (k+m+3)
    ∃ C : Calibration k m, ∀ G : Charge C.p,
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * gain C G r ≤ (m+2:ℝ)*sSup (IID.seededRewards ν L (k+m+2) (k+1))) ∧
      (let z := gain C G r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.seededValue ν (k+1) (k+m+2)) := by
  simp only [IID.seeded_original]
  obtain ⟨C,h⟩ := original k m
  refine ⟨C,fun G => ⟨?_,(h G).2⟩⟩
  intro L
  rw [(IID.seeded_optimal ν L (k+m+2) (k+1)).csSup_eq,
    ← (IID.optimal L (k+m+2) (k+1)).csSup_eq]
  exact (h G).1 L

end
end Prophet58.Polar
