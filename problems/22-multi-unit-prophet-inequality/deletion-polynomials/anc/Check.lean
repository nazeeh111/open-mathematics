import Prophet58.CoinComplete

/-! The adjacent comparison under both formulations of private randomness.
The inequalities specify the two budget conditions without abbreviations. -/
namespace Prophet58.IID
noncomputable section
open Set Real MeasureTheory

theorem direct_coin {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T)
    (hm : 13 ≤ T+1-k) (hu : 8*(T+1-k) ≤ k)
    (h : 57 ≤ T+1-k ∨ 8*(T+1-k)+640 ≤ k) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (rewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    √(k*((T:ℝ)+1-k)/((T:ℝ)+1)) / (4000*((T:ℝ)+1-k)*T) < v T-v (T+1) :=
  coin_bound hk ht ⟨hm,hu,h⟩

theorem direct_coin_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T)
    (hm : 13 ≤ T+1-k) (hu : 8*(T+1-k) ≤ k)
    (h : 57 ≤ T+1-k ∨ 8*(T+1-k)+640 ≤ k) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    √(k*((T:ℝ)+1-k)/((T:ℝ)+1)) / (4000*((T:ℝ)+1-k)*T) < v T-v (T+1) :=
  coin_seeded ν hk ht ⟨hm,hu,h⟩

end
end Prophet58.IID

#check Prophet58.IID.direct_coin
#check Prophet58.IID.direct_coin_private
#check Prophet58.Coin.finite_product
#check Prophet58.Coin.deletion_cost

#print axioms Prophet58.IID.direct_coin
#print axioms Prophet58.IID.direct_coin_private
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.Coin.on_atom
#print axioms Prophet58.Coin.on_one
#print axioms Prophet58.Coin.on_shift
#print axioms Prophet58.Coin.on_step
#print axioms Prophet58.Coin.on_scale
#print axioms Prophet58.Coin.on_trial
#print axioms Prophet58.Coin.linear
#print axioms Prophet58.Coin.drift_step
#print axioms Prophet58.Coin.center_change
#print axioms Prophet58.Coin.center_step
#print axioms Prophet58.Coin.above_zero
#print axioms Prophet58.Coin.above_next
#print axioms Prophet58.Coin.above_dirac
#print axioms Prophet58.Coin.mass_eq
#print axioms Prophet58.Coin.trial_mass
#print axioms Prophet58.Coin.trial_drift
#print axioms Prophet58.Coin.trial_center
#print axioms Prophet58.Coin.bin_moments
#print axioms Prophet58.Coin.shift_drift
#print axioms Prophet58.Coin.shift_center
#print axioms Prophet58.Coin.shift_above
#print axioms Prophet58.Coin.recursion
#print axioms Prophet58.Coin.combined
#print axioms Prophet58.Coin.weighted
#print axioms Prophet58.Coin.hit_coeff
#print axioms Prophet58.Coin.tail_diff
#print axioms Prophet58.Coin.excess
#print axioms Prophet58.Coin.at_mean
#print axioms Prophet58.Coin.coefficient
#print axioms Prophet58.Coin.peak_all
#print axioms Prophet58.Coin.premium_square
#print axioms Prophet58.Coin.Off.ne
#print axioms Prophet58.Coin.Sector.first
#print axioms Prophet58.Coin.Sector.ne
#print axioms Prophet58.Coin.Sector.mix
#print axioms Prophet58.Coin.Sector.turn
#print axioms Prophet58.Coin.ratios
#print axioms Prophet58.Coin.log_cubic
#print axioms Prophet58.Coin.log_increment
#print axioms Prophet58.Coin.corrected_step
#print axioms Prophet58.Coin.corrected_anti
#print axioms Prophet58.Coin.small_log
#print axioms Prophet58.Coin.residual_sharp
#print axioms Prophet58.Coin.residual_pair
#print axioms Prophet58.Coin.exp_gain
#print axioms Prophet58.Coin.log_pair
#print axioms Prophet58.Coin.refined
#print axioms Prophet58.Coin.pair_diff
#print axioms Prophet58.Coin.split_coins
#print axioms Prophet58.Coin.exchange
#print axioms Prophet58.Coin.exchange_bounds
#print axioms Prophet58.Coin.compact
#print axioms Prophet58.Coin.continuous_expect
#print axioms Prophet58.Coin.optimum
#print axioms Prophet58.Coin.no_pair
#print axioms Prophet58.Coin.flat
#print axioms Prophet58.Coin.shape
#print axioms Prophet58.Coin.coins_data
#print axioms Prophet58.Coin.reduction
#print axioms Prophet58.Coin.split_one
#print axioms Prophet58.Coin.split_insert
#print axioms Prophet58.Coin.normalized_factor
#print axioms Prophet58.Coin.recurse
#print axioms Prophet58.Coin.corrected_square
#print axioms Prophet58.Coin.binomial_line
#print axioms Prophet58.Coin.score_formula
#print axioms Prophet58.Coin.bernoulli_line
#print axioms Prophet58.Coin.feedback_range
#print axioms Prophet58.Coin.feedback_lt
#print axioms Prophet58.Coin.feedback_order
#print axioms Prophet58.Coin.grid_exists
#print axioms Prophet58.Coin.Grid.x_zero
#print axioms Prophet58.Coin.Grid.x_next
#print axioms Prophet58.Coin.Grid.x_top
#print axioms Prophet58.Coin.Grid.x_pos
#print axioms Prophet58.Coin.Grid.inc
#print axioms Prophet58.Coin.Grid.x_bound
#print axioms Prophet58.Coin.Grid.first
#print axioms Prophet58.Coin.Grid.gap_nonneg
#print axioms Prophet58.Coin.Grid.width_eq
#print axioms Prophet58.Coin.Grid.width_pos
#print axioms Prophet58.Coin.Grid.prob
#print axioms Prophet58.Coin.Grid.normalize
#print axioms Prophet58.Coin.Grid.next_mean
#print axioms Prophet58.Coin.Grid.moments
#print axioms Prophet58.Coin.Grid.variance_step
#print axioms Prophet58.Coin.Grid.real_roots
#print axioms Prophet58.Coin.Grid.initial
#print axioms Prophet58.Coin.Grid.free
#print axioms Prophet58.Coin.Grid.rise
#print axioms Prophet58.Coin.Grid.line
#print axioms Prophet58.Coin.Grid.origin
#print axioms Prophet58.Coin.Grid.slopes_link
#print axioms Prophet58.Coin.Grid.next_slope
#print axioms Prophet58.Coin.Grid.curve
#print axioms Prophet58.Coin.Grid.at_left
#print axioms Prophet58.Coin.Grid.at_right
#print axioms Prophet58.Coin.Grid.place
#print axioms Prophet58.Coin.Grid.slope_inc
#print axioms Prophet58.Coin.Grid.lower_right
#print axioms Prophet58.Coin.Grid.lower_left
#print axioms Prophet58.Coin.Grid.below
#print axioms Prophet58.Coin.Grid.dominate
#print axioms Prophet58.Coin.Grid.nonnegative
#print axioms Prophet58.Coin.Grid.first_line
#print axioms Prophet58.Coin.Grid.mesh_error
#print axioms Prophet58.Coin.Grid.premium_step
#print axioms Prophet58.Coin.Grid.action
#print axioms Prophet58.Coin.Grid.walk
#print axioms Prophet58.Coin.Grid.end_bound
#print axioms Prophet58.Coin.Grid.transit
#print axioms Prophet58.Coin.Grid.cost_step
#print axioms Prophet58.Coin.Grid.variance_bound
#print axioms Prophet58.Coin.Grid.terminal_variance
#print axioms Prophet58.Coin.radius_eq
#print axioms Prophet58.Coin.radius_pos
#print axioms Prophet58.Coin.radius_big
#print axioms Prophet58.Coin.area_bound
#print axioms Prophet58.Coin.Grid.price
#print axioms Prophet58.Coin.vanishing
#print axioms Prophet58.Coin.cost_bound
#print axioms Prophet58.Coin.shrink
#print axioms Prophet58.Coin.loss_floor
#print axioms Prophet58.Coin.cost_ceiling
#print axioms Prophet58.Coin.region
#print axioms Prophet58.Coin.scalar
#print axioms Prophet58.Coin.large_surplus
#print axioms Prophet58.Coin.margin
#print axioms Prophet58.Coin.positive
#print axioms Prophet58.Coin.stripe
#print axioms Prophet58.Coin.explicit
#print axioms Prophet58.Coin.transfer
#print axioms Prophet58.Coin.finite_product
#print axioms Prophet58.Coin.deletion_cost
#print axioms Prophet58.IID.coin_bound
#print axioms Prophet58.IID.coin_decreasing
#print axioms Prophet58.IID.coin_seeded
