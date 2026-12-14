import Prophet58.PairComplete

/-! Restate the infimum using direct, adapted acceptance events. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Filter Topology

def direct (n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n 2) / (∫ w, sSup (topKSums w 2) ∂draws L n))

theorem direct_eq (n : ℕ) : direct n = ratioInf 2 n := by
  simp only [direct, ratioInf, rewards_eq]

theorem direct_drop (T : ℕ) (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < direct T - direct (T+1) := by
  rw [direct_eq, direct_eq]
  exact two_choice h

example {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (T : ℕ) (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < seededValue ν 2 T - seededValue ν 2 (T+1) :=
  two_seeded ν h

example : Tendsto (ratioInf 2) atTop (𝓝 (⨅ i : ℕ, ratioInf 2 (2+i))) :=
  two_limit.2.1

example (T : ℕ) (h : 2 ≤ T) :
    (⨅ i : ℕ, ratioInf 2 (2+i)) + 1/(500*(T-1:ℝ)) < ratioInf 2 T :=
  two_limit.2.2 T h

end
end Prophet58.IID

#check Prophet58.IID.direct_drop
#check Prophet58.IID.two_choice
#check Prophet58.IID.two_seeded
#check Prophet58.IID.two_limit

#print axioms Prophet58.IID.direct_drop
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.early
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Band.jumps
#print axioms Prophet58.Band.checked
#print axioms Prophet58.Band.envelope
#print axioms Prophet58.Band.materialize
#print axioms Prophet58.Band.payment_upper
#print axioms Prophet58.Band.payment_lower
#print axioms Prophet58.Band.estimates
#print axioms Prophet58.Band.comparison
#print axioms Prophet58.Pair.loss
#print axioms Prophet58.Pair.pieces_checked
#print axioms Prophet58.Pair.validated
#print axioms Prophet58.Pair.curves
#print axioms Prophet58.Pair.last_cost
#print axioms Prophet58.Pair.first_cost
#print axioms Prophet58.Pair.net_bound
#print axioms Prophet58.Pair.forced_bound
#print axioms Prophet58.Pair.fee_bound
#print axioms Prophet58.Pair.slack
#print axioms Prophet58.Pair.original_tail
#print axioms Prophet58.Pair.drop
#print axioms Prophet58.IID.two_choice
#print axioms Prophet58.IID.two_decreasing
#print axioms Prophet58.IID.two_requested
#print axioms Prophet58.IID.two_seeded
#print axioms Prophet58.IID.two_limit
