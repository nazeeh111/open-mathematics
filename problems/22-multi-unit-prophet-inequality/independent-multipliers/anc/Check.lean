import Prophet58.TiltComplete

/-! Direct tests against the product-law problem and the two-choice split. -/
namespace Prophet58.Tilt
noncomputable section
open Set MeasureTheory

theorem direct_original (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    (∃ p ∈ Ioo (0:ℝ) 1, ∃ J, Pooled k m r J ∧
      Nonempty (Profile.Plan p (k+1) (m+2) J)) ∧
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ J, Pooled k m r J →
      ∀ Q : Profile.Plan p (k+1) (m+2) J, ∀ G : Profile m, ∃ t,
        Q.matches t ∧ G.Marked p (k+1) (m+2) (m+2:ℝ) J t ∧
        (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
          + mean L * G.gain k r t ≤ (m+2:ℝ)*sSup (IID.rewards L (k+m+2) (k+1))) ∧
        (let z := G.gain k r t
         r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2)) := by
  rw [IID.original (show k+1 ≤ k+m+3 by omega),IID.original (show k+1 ≤ k+m+2 by omega)]
  constructor
  · obtain ⟨p,hp,J,_,h,Q,_⟩ := Profile.uniform k m
    exact ⟨p,hp,J,h,⟨Q⟩⟩
  intro p hp J h Q G
  have hr : 0 ≤ val (k+1) (k+m+3) := by
    apply val_lower
    intro L
    exact div_nonneg (online_nonnegative L _ _) (L.positive.le.trans (prophet_min L (k+m+2) k))
  obtain ⟨t,c,ht⟩ := G.mark Q hp.2 (show 0 ≤ (m+2:ℝ) by positivity) le_rfl
  refine ⟨t,c,ht,?_,G.compare ht h hr⟩
  intro L
  rw [IID.original_prophet L (by omega),(IID.optimal L (k+m+2) (k+1)).csSup_eq]
  exact G.reward ht h hr L

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    let r := IID.seededValue ν (k+1) (k+m+3)
    (∃ p ∈ Ioo (0:ℝ) 1, ∃ J, Pooled k m r J ∧
      Nonempty (Profile.Plan p (k+1) (m+2) J)) ∧
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ J, Pooled k m r J →
      ∀ Q : Profile.Plan p (k+1) (m+2) J, ∀ G : Profile m, ∃ t,
        Q.matches t ∧ G.Marked p (k+1) (m+2) (m+2:ℝ) J t ∧
        (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
          + mean L * G.gain k r t ≤ (m+2:ℝ)*sSup (IID.seededRewards ν L (k+m+2) (k+1))) ∧
        (let z := G.gain k r t
         r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.seededValue ν (k+1) (k+m+2)) := by
  simp only [IID.seeded_original]
  obtain ⟨a,b⟩ := direct_original k m
  refine ⟨a,?_⟩
  intro p hp J h Q G
  obtain ⟨t,e,c,u,v⟩ := b p hp J h Q G
  refine ⟨t,e,c,?_,v⟩
  intro L
  rw [(IID.seeded_optimal ν L (k+m+2) (k+1)).csSup_eq,
    ← (IID.optimal L (k+m+2) (k+1)).csSup_eq]
  exact u L

theorem direct_debit :
    (11:ℝ)/16*(16/11)^2+5/16*0^2 < 2*3/(3+1) ∧
    (5227154733:ℝ)/21500743712000 ≤ trial.debit 1 ∧
    ¬ trial.sufficient 1 :=
  ⟨moments.2.2.1,positive_debit,false_test⟩

end
end Prophet58.Tilt

#check Prophet58.Tilt.direct_original
#check Prophet58.Tilt.direct_seeded
#check Prophet58.Tilt.direct_debit
#check Prophet58.Tilt.seeded
#check Prophet58.Tilt.Profile.free
#check Prophet58.Tilt.shift

#print axioms Prophet58.Tilt.direct_original
#print axioms Prophet58.Tilt.direct_seeded
#print axioms Prophet58.Tilt.direct_debit
#print axioms Prophet58.Tilt.Profile.respond_at
#print axioms Prophet58.Tilt.Profile.joint
#print axioms Prophet58.Tilt.Profile.floor_cont
#print axioms Prophet58.Tilt.Profile.floor_le
#print axioms Prophet58.Tilt.Profile.le_floor
#print axioms Prophet58.Tilt.Profile.floor_nonneg
#print axioms Prophet58.Tilt.Profile.floor_label
#print axioms Prophet58.Tilt.Profile.forced_label
#print axioms Prophet58.Tilt.Profile.policy
#print axioms Prophet58.Tilt.Profile.gap_bound
#print axioms Prophet58.Tilt.Profile.bounded
#print axioms Prophet58.Tilt.Profile.debit_nonneg
#print axioms Prophet58.Tilt.Profile.payment
#print axioms Prophet58.Tilt.Profile.least
#print axioms Prophet58.Tilt.Profile.debit_zero
#print axioms Prophet58.Tilt.Profile.mark
#print axioms Prophet58.Tilt.Profile.masses
#print axioms Prophet58.Tilt.pivot_le
#print axioms Prophet58.Tilt.mixed
#print axioms Prophet58.Tilt.corners
#print axioms Prophet58.Tilt.beta_pool
#print axioms Prophet58.Tilt.Profile.dominates
#print axioms Prophet58.Tilt.Profile.free
#print axioms Prophet58.Tilt.Profile.line_free
#print axioms Prophet58.Tilt.moments
#print axioms Prophet58.Tilt.clip_cont
#print axioms Prophet58.Tilt.clip_value
#print axioms Prophet58.Tilt.test_cont
#print axioms Prophet58.Tilt.test_eq
#print axioms Prophet58.Tilt.shortfall
#print axioms Prophet58.Tilt.positive_debit
#print axioms Prophet58.Tilt.false_test
#print axioms Prophet58.Tilt.shift
#print axioms Prophet58.Tilt.Profile.layer_reward
#print axioms Prophet58.Tilt.Profile.reward
#print axioms Prophet58.Tilt.Profile.compare
#print axioms Prophet58.Tilt.Profile.uniform
#print axioms Prophet58.Tilt.original
#print axioms Prophet58.Tilt.seeded
