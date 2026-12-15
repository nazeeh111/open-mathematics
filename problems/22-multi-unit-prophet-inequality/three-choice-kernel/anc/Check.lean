import Prophet58.TrioComplete

/-! Restate the infimum using direct, adapted acceptance events. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Filter Topology

def direct (n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n 3) / (∫ w, sSup (topKSums w 3) ∂draws L n))

theorem direct_eq (n : ℕ) : direct n = ratioInf 3 n := by
  simp only [direct, ratioInf, rewards_eq]

theorem direct_drop (T : ℕ) (h : 3 ≤ T) :
    1/(100*T*(T-2:ℝ)) < direct T - direct (T+1) := by
  rw [direct_eq, direct_eq]
  exact three_choice h

example {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (T : ℕ) (h : 3 ≤ T) :
    1/(100*T*(T-2:ℝ)) < seededValue ν 3 T - seededValue ν 3 (T+1) :=
  three_seeded ν h

example : Tendsto (ratioInf 3) atTop (𝓝 (⨅ i : ℕ, ratioInf 3 (3+i))) :=
  three_limit.2.1

example (T : ℕ) (h : 3 ≤ T) :
    (⨅ i : ℕ, ratioInf 3 (3+i)) + (1/(200*(T-2:ℝ)) + 1/(200*(T-1:ℝ))) < ratioInf 3 T :=
  three_limit.2.2 T h

end
end Prophet58.IID

#check Prophet58.IID.direct_drop
#check Prophet58.IID.three_choice
#check Prophet58.IID.three_seeded
#check Prophet58.IID.three_limit

#print axioms Prophet58.IID.direct_drop
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.IID.original
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Band.envelope
#print axioms Prophet58.Trio.jumps
#print axioms Prophet58.Trio.checked
#print axioms Prophet58.Trio.materialize
#print axioms Prophet58.Trio.payment_upper
#print axioms Prophet58.Trio.payment_lower
#print axioms Prophet58.Trio.estimates
#print axioms Prophet58.Trio.initial
#print axioms Prophet58.Trio.comparison
#print axioms Prophet58.Trio.compare
#print axioms Prophet58.Triple.loss
#print axioms Prophet58.Strip.complete
#print axioms Prophet58.Strip.Certified.model
#print axioms Prophet58.Strip.short_jump
#print axioms Prophet58.Strip.spatial
#print axioms Prophet58.Strip.temporal
#print axioms Prophet58.Strip.discounted
#print axioms Prophet58.Strip.vertex
#print axioms Prophet58.Strip.gate
#print axioms Prophet58.Strip.cap_form
#print axioms Prophet58.Strip.Model.root
#print axioms Prophet58.Strip.Model.interior
#print axioms Prophet58.Strip.Model.walk
#print axioms Prophet58.Strip.net_bound
#print axioms Prophet58.Strip.allocation
#print axioms Prophet58.Trio.second_hinge
#print axioms Prophet58.Strip.beta_bound
#print axioms Prophet58.Strip.pooled
#print axioms Prophet58.Strip.slack
#print axioms Prophet58.Strip.beyond
#print axioms Prophet58.Strip.drop
#print axioms Prophet58.Strip.long_run
#print axioms Prophet58.IID.three_choice
#print axioms Prophet58.IID.three_decreasing
#print axioms Prophet58.IID.three_requested
#print axioms Prophet58.IID.three_seeded
#print axioms Prophet58.IID.three_limit
#print axioms Prophet58.Trio.small
#print axioms Prophet58.Trio.separation
#print axioms Prophet58.Trio.enclose
#print axioms Prophet58.IID.three_first
#print axioms Prophet58.IID.three_finite
