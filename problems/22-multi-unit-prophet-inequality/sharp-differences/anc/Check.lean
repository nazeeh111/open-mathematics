import Prophet58.CrossComplete

/-! The two finite comparisons of separate infima. These statements expand
the law, online reward and realized top-k sum at both horizons. -/
namespace Prophet58.IID
noncomputable section
open Set Real MeasureTheory

theorem direct_comparison {k T : ℕ} (hk : 1 ≤ k) (ht : k < T) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (rewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    Crossing.Comparison k T (v T) (v (T+1)) :=
  crossing hk ht

theorem direct_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k T : ℕ} (hk : 1 ≤ k) (ht : k < T) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    Crossing.Comparison k T (v T) (v (T+1)) :=
  crossing_seeded ν hk ht

end
end Prophet58.IID

#check Prophet58.IID.direct_comparison
#check Prophet58.IID.direct_private

#print axioms Prophet58.IID.direct_comparison
#print axioms Prophet58.IID.direct_private
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.Threshold.Maximizer.sharp
#print axioms Prophet58.Crossing.surplus
#print axioms Prophet58.Crossing.expand
#print axioms Prophet58.Crossing.attain
#print axioms Prophet58.Crossing.Visits.mono
#print axioms Prophet58.Crossing.Visits.add
#print axioms Prophet58.Crossing.Visits.scale
#print axioms Prophet58.Crossing.Visits.sub
#print axioms Prophet58.Crossing.Visits.line
#print axioms Prophet58.Crossing.call_ge
#print axioms Prophet58.Crossing.call_eq
#print axioms Prophet58.Crossing.gain_eq
#print axioms Prophet58.Crossing.gap_nonneg
#print axioms Prophet58.Crossing.continuous_dilate
#print axioms Prophet58.Crossing.price_nonneg
#print axioms Prophet58.Crossing.dilate_pay
#print axioms Prophet58.Crossing.change
#print axioms Prophet58.Crossing.diff_nonneg
#print axioms Prophet58.Crossing.lengthen_line
#print axioms Prophet58.Crossing.shorten_line
#print axioms Prophet58.Crossing.mix_price
#print axioms Prophet58.Crossing.forward_le
#print axioms Prophet58.Crossing.backward_le
#print axioms Prophet58.Crossing.forward_nonneg
#print axioms Prophet58.Crossing.frac
#print axioms Prophet58.Crossing.lengthen_start
#print axioms Prophet58.Crossing.shorten_start
#print axioms Prophet58.Crossing.Visits.line_le
#print axioms Prophet58.Crossing.regular_line
#print axioms Prophet58.Crossing.regular_unpaid
#print axioms Prophet58.Crossing.regular_energy
#print axioms Prophet58.Crossing.small_rate
#print axioms Prophet58.Crossing.slack_nonneg
#print axioms Prophet58.Crossing.drift
#print axioms Prophet58.Crossing.square
#print axioms Prophet58.Crossing.potential_nn
#print axioms Prophet58.Crossing.energy_point
#print axioms Prophet58.Crossing.energy_le
#print axioms Prophet58.Crossing.both
#print axioms Prophet58.Crossing.regular_defect
#print axioms Prophet58.Crossing.defect_eq
#print axioms Prophet58.Crossing.reward_attained
#print axioms Prophet58.Crossing.regular_local
#print axioms Prophet58.Crossing.forward_pair
#print axioms Prophet58.Crossing.backward_pair
#print axioms Prophet58.Crossing.backward_formula
#print axioms Prophet58.Crossing.forward_identity
#print axioms Prophet58.Crossing.backward_identity
#print axioms Prophet58.Crossing.finite
#print axioms Prophet58.IID.crossing
#print axioms Prophet58.IID.crossing_seeded
