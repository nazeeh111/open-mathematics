import Prophet58.MeshComplete

/-! Restate the infimum using direct, adapted acceptance events. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Filter Topology

def directOne (n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n 1) / (∫ w, sSup (topKSums w 1) ∂draws L n))

theorem direct_one_eq (n : ℕ) : directOne n = ratioInf 1 n := by
  simp only [directOne, ratioInf, rewards_eq]

theorem direct_one_drop (T : ℕ) (h : 1 ≤ T) :
    1/(100*(T:ℝ)^2) < directOne T - directOne (T+1) := by
  rw [direct_one_eq, direct_one_eq]
  exact one_choice h

example {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (T : ℕ) (h : 1 ≤ T) :
    1/(100*(T:ℝ)^2) < seededValue ν 1 T - seededValue ν 1 (T+1) :=
  one_seeded_gap ν h

example : Tendsto (ratioInf 1) atTop (𝓝 (⨅ i : ℕ, ratioInf 1 (1+i))) :=
  one_limit.2.1

example (T : ℕ) (h : 1 ≤ T) :
    (⨅ i : ℕ, ratioInf 1 (1+i)) + 1/(100*(T:ℝ)) < ratioInf 1 T :=
  one_limit.2.2 T h

end
end Prophet58.IID

#check Prophet58.IID.direct_one_drop
#check Prophet58.IID.one_choice
#check Prophet58.IID.one_seeded_gap
#check Prophet58.IID.one_limit

#print axioms Prophet58.IID.direct_one_drop
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.IID.original
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.One.supply_move
#print axioms Prophet58.One.finite
#print axioms Prophet58.One.drop
#print axioms Prophet58.IID.one_decreasing
#print axioms Prophet58.IID.one_seeded
#print axioms Prophet58.Mesh.exists_boundary
#print axioms Prophet58.Mesh.knots
#print axioms Prophet58.Mesh.Cuts.read
#print axioms Prophet58.Mesh.Cuts.objective
#print axioms Prophet58.Mesh.Boundary.identity
#print axioms Prophet58.Mesh.balanceSlope_lower
#print axioms Prophet58.Mesh.derivative
#print axioms Prophet58.Mesh.exchange
#print axioms Prophet58.Mesh.viable_end
#print axioms Prophet58.Mesh.end_credit
#print axioms Prophet58.Mesh.guard
#print axioms Prophet58.Mesh.boundary_shift
#print axioms Prophet58.Mesh.gap
#print axioms Prophet58.Mesh.convert_ratio
#print axioms Prophet58.Mesh.Check.bracket
#print axioms Prophet58.Mesh.Check.early
#print axioms Prophet58.Mesh.large
#print axioms Prophet58.Mesh.drop
#print axioms Prophet58.Mesh.long_run
#print axioms Prophet58.IID.one_choice
#print axioms Prophet58.IID.one_requested
#print axioms Prophet58.IID.one_seeded_gap
#print axioms Prophet58.IID.one_limit
