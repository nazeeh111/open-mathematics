import Prophet58.BoundaryGeomBinomial
import Prophet58.Tail
import Prophet58.Seed

/-! Application of the geometric upper bound to the cost at the
true separator. Both signs are retained in passing to the infimum. -/
namespace Prophet58.Geom
noncomputable section
open MeasureTheory

def gain (k m : ℕ) (p r : ℝ) :=
  (k+1:ℝ)*(1-r)-root m p-radius m p

theorem gain_le {k m : ℕ} (C : Calibration k m) :
    gain k m C.p (val (k+1) (k+m+3)) ≤ deficit C.t - cost (m+2) C.t := by
  have h := (Polar.tree_bound C.support.2.le C.fit C.valid).trans
    (finite (k+1) m C.support.1.le C.support.2).2
  unfold gain
  linarith only [h,C.exact_deficit]

theorem original (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    ∃ p ∈ Set.Ioo (0:ℝ) 1, (k+1:ℝ)*(1-r)=(m+2:ℝ)*r*Calibration.betaTail k (m+2) p ∧
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * gain k m p r ≤ (m+2:ℝ)*sSup (IID.rewards L (k+m+2) (k+1))) ∧
      (let z := gain k m p r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2)) := by
  rw [IID.original (show k+1 ≤ k+m+3 by omega),IID.original (show k+1 ≤ k+m+2 by omega)]
  obtain ⟨C⟩ := calibration k m
  refine ⟨C.p,C.support,C.tail_identity,?_⟩
  have h := gain_le C
  constructor
  · intro L
    rw [IID.original_prophet L (by omega),(IID.optimal L (k+m+2) (k+1)).csSup_eq]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h L.positive.le)).trans (C.reward L)
  · exact (add_le_add le_rfl (min_le_min (div_le_div_of_nonneg_right h (by positivity))
      (div_le_div_of_nonneg_right h (by positivity)))).trans C.comparison

theorem seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    let r := IID.seededValue ν (k+1) (k+m+3)
    ∃ p ∈ Set.Ioo (0:ℝ) 1, (k+1:ℝ)*(1-r)=(m+2:ℝ)*r*Calibration.betaTail k (m+2) p ∧
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * gain k m p r ≤ (m+2:ℝ)*sSup (IID.seededRewards ν L (k+m+2) (k+1))) ∧
      (let z := gain k m p r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.seededValue ν (k+1) (k+m+2)) := by
  simp only [IID.seeded_original]
  obtain ⟨p,hp,e,h⟩ := original k m
  refine ⟨p,hp,e,?_,h.2⟩
  intro L
  rw [(IID.seeded_optimal ν L (k+m+2) (k+1)).csSup_eq,
    ← (IID.optimal L (k+m+2) (k+1)).csSup_eq]
  exact h.1 L

end
end Prophet58.Geom
