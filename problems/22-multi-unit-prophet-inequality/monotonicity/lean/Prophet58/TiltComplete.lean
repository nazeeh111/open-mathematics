import Prophet58.TiltReward
import Prophet58.TiltCounter
import Prophet58.TiltOrder
import Prophet58.Seed

/-! One calibrated schedule, all profiles, all eligible laws. The
comparison uses actual online policies and the top-k benchmark. -/

namespace Prophet58.Tilt
noncomputable section
open MeasureTheory Set

theorem original (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ J,
      Schedule p (k+1) (m+2) J ∧ Pooled k m r J ∧
      ∃ Q : Profile.Plan p (k+1) (m+2) J, ∀ G : Profile m, ∃ t,
        Q.matches t ∧ G.Marked p (k+1) (m+2) (m+2:ℝ) J t ∧
        (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
          + mean L * G.gain k r t ≤ (m+2:ℝ)*sSup (IID.rewards L (k+m+2) (k+1))) ∧
        (let z := G.gain k r t
         r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2)) := by
  rw [IID.original (show k+1 ≤ k+m+3 by omega),IID.original (show k+1 ≤ k+m+2 by omega)]
  obtain ⟨p,hp,J,s,h,Q,w⟩ := Profile.uniform k m
  refine ⟨p,hp,J,s,h,Q,?_⟩
  intro G
  obtain ⟨t,c,ht,a,b⟩ := w G
  refine ⟨t,c,ht,?_,b⟩
  intro L
  rw [IID.original_prophet L (by omega),(IID.optimal L (k+m+2) (k+1)).csSup_eq]
  exact a L

theorem seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    let r := IID.seededValue ν (k+1) (k+m+3)
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ J,
      Schedule p (k+1) (m+2) J ∧ Pooled k m r J ∧
      ∃ Q : Profile.Plan p (k+1) (m+2) J, ∀ G : Profile m, ∃ t,
        Q.matches t ∧ G.Marked p (k+1) (m+2) (m+2:ℝ) J t ∧
        (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
          + mean L * G.gain k r t ≤ (m+2:ℝ)*sSup (IID.seededRewards ν L (k+m+2) (k+1))) ∧
        (let z := G.gain k r t
         r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.seededValue ν (k+1) (k+m+2)) := by
  simp only [IID.seeded_original]
  obtain ⟨p,hp,J,s,h,Q,w⟩ := original k m
  refine ⟨p,hp,J,s,h,Q,?_⟩
  intro G
  obtain ⟨t,c,ht,a,b⟩ := w G
  refine ⟨t,c,ht,?_,b⟩
  intro L
  rw [(IID.seeded_optimal ν L (k+m+2) (k+1)).csSup_eq,
    ← (IID.optimal L (k+m+2) (k+1)).csSup_eq]
  exact a L

end
end Prophet58.Tilt
