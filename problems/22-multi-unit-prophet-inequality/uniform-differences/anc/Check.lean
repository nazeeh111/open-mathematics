import Prophet58.ScoreComplete

/-! The upper comparison of separate infima. These statements expand
the law, online reward and realized top-k sum at both horizons. -/
namespace Prophet58.IID
noncomputable section
open Set Real MeasureTheory

theorem direct_upper {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (rewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    v T - v (T+1) ≤ 2/(T:ℝ)*√((k:ℝ)/((T+1:ℝ)*(T+1-k))) :=
  score_upper hk ht

theorem direct_random {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    v T - v (T+1) ≤ 2/(T:ℝ)*√((k:ℝ)/((T+1:ℝ)*(T+1-k))) :=
  score_seeded ν hk ht

end
end Prophet58.IID

#check Prophet58.IID.direct_upper
#check Prophet58.IID.direct_random

#print axioms Prophet58.IID.direct_upper
#print axioms Prophet58.IID.direct_random
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.Threshold.Maximizer.sharp
#print axioms Prophet58.Score.endpt
#print axioms Prophet58.Score.Good.bounds
#print axioms Prophet58.Score.band
#print axioms Prophet58.Score.Good.rising
#print axioms Prophet58.Score.Good.falling
#print axioms Prophet58.Score.charge_cont
#print axioms Prophet58.Score.continuous_trial
#print axioms Prophet58.Score.charge_nn
#print axioms Prophet58.Score.quad_nn
#print axioms Prophet58.Score.quad_up
#print axioms Prophet58.Score.high
#print axioms Prophet58.Score.empty
#print axioms Prophet58.Score.transition
#print axioms Prophet58.Score.immediate
#print axioms Prophet58.Score.slack
#print axioms Prophet58.Score.stop
#print axioms Prophet58.Score.shift
#print axioms Prophet58.Score.root
#print axioms Prophet58.Score.tangent
#print axioms Prophet58.Score.slope
#print axioms Prophet58.Score.endpoint
#print axioms Prophet58.Score.rescale
#print axioms Prophet58.Score.raw_estimate
#print axioms Prophet58.Score.dilation
#print axioms Prophet58.Score.reweight
#print axioms Prophet58.Score.linear
#print axioms Prophet58.Score.good
#print axioms Prophet58.Score.identity
#print axioms Prophet58.Score.value_interval
#print axioms Prophet58.Score.test
#print axioms Prophet58.Score.supply_trial
#print axioms Prophet58.Score.paid
#print axioms Prophet58.Score.trial_bound
#print axioms Prophet58.Score.full
#print axioms Prophet58.Score.half
#print axioms Prophet58.Score.fourth_aux
#print axioms Prophet58.Score.fourth
#print axioms Prophet58.Score.quartic
#print axioms Prophet58.Score.excess_bound
#print axioms Prophet58.Score.excess_two
#print axioms Prophet58.Score.excess_three
#print axioms Prophet58.Score.one_tail
#print axioms Prophet58.Score.exp_small
#print axioms Prophet58.Score.exp_tail
#print axioms Prophet58.Score.chord
#print axioms Prophet58.Score.from_zero
#print axioms Prophet58.Score.Good.concave_price
#print axioms Prophet58.Score.Good.fee
#print axioms Prophet58.Score.realizes
#print axioms Prophet58.Score.pot_ge
#print axioms Prophet58.Score.pot_nn
#print axioms Prophet58.Score.pot_inc
#print axioms Prophet58.Score.start_zero
#print axioms Prophet58.Score.chord_slope
#print axioms Prophet58.Score.one_step
#print axioms Prophet58.Score.cp
#print axioms Prophet58.Score.compare_dp
#print axioms Prophet58.Score.tail_cont
#print axioms Prophet58.Score.perturb_mass
#print axioms Prophet58.Score.tail_bound
#print axioms Prophet58.Score.propagate
#print axioms Prophet58.Score.first_small
#print axioms Prophet58.Score.first_long
#print axioms Prophet58.Score.two_small
#print axioms Prophet58.Score.three_small
#print axioms Prophet58.Score.crude
#print axioms Prophet58.Score.small_loss
#print axioms Prophet58.Score.delete
#print axioms Prophet58.Score.excess_identity
#print axioms Prophet58.Score.lower_prophet
#print axioms Prophet58.Score.mass_linear
#print axioms Prophet58.Score.lower_sparse
#print axioms Prophet58.Score.dense
#print axioms Prophet58.Score.exact_one
#print axioms Prophet58.Score.low_one
#print axioms Prophet58.Score.sparse
#print axioms Prophet58.Score.ready
#print axioms Prophet58.Score.units
#print axioms Prophet58.Score.multi
#print axioms Prophet58.Score.single
#print axioms Prophet58.IID.score_upper
#print axioms Prophet58.IID.score_seeded
