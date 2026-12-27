import Prophet58

/-!
User-level signatures and tests. Run from the Lean project with verify.sh.
The examples preventing unintended substitutions use definitional equality
or the type of the theorem, never approximate floating-point comparisons.
-/
open Prophet58 Real

example (k : ℕ) :
    1/(1000*((k:ℝ)+1))*√(((k:ℝ)+1)/(k+2:ℝ)) ≤
    val (k+1) (k+1) - val (k+1) (k+2) := by
  fail_if_success exact first_step k
  exact one_rejection k

example : 93365316980676836627063622 / 10^26 < val 2 3 ∧
          val 2 3 < 93365316980676836627063623 / 10^26 := by
  fail_if_success exact And.intro Three.universal_lower Three.four_bound
  exact Three.enclosure

example : requested 2 3 ≤ val 2 3 - val 2 4 := by
  fail_if_success exact first_step 1
  exact Three.second_step

example : ∃ L : Law, online L 4 2 / prophet L 4 2 < online L 5 2 / prophet L 5 2 :=
  Ternary.fixed_law_increase

example (k M : ℕ) (hk : k ≥ 1) (hM : M ≥ 2) :
    Ledger.BoundedTable k M ∨ Ledger.ContinuousTable k M := by
  fail_if_success exact Ledger.tables M k hM hk
  exact Ledger.tables k M hk hM

example (k m : ℕ) :
    ∃ p ∈ Set.Ioo (0:ℝ) 1, ∃ J, Schedule p (k+1) (m+2) J ∧
      Pooled k m (val (k+1) (k+m+3)) J := by
  fail_if_success exact Threshold.pooled_schedule m k
  exact Threshold.pooled_schedule k m

example (k m : ℕ) : Nonempty (Calibration k m) := calibration k m

example (k n : ℕ) (hn : k ≤ n) : IID.ratioInf k n = val k n := by
  fail_if_success exact IID.original (show k ≤ k from le_rfl)
  exact IID.original hn

example (K : ℕ) (hk : 1 ≤ K) :
    3/(2800*((K:ℝ)+1)) < IID.ratioInf K (K+1) - IID.ratioInf K (K+2) := by
  fail_if_success exact IID.first_drop K
  exact Second.original_drop hk

example (K : ℕ) (hk : 1 ≤ K) :
    3/(512*((K:ℝ)+1)) ≤ IID.ratioInf K K - IID.ratioInf K (K+1) ∧
    3/(2800*((K:ℝ)+1)) < IID.ratioInf K (K+1) - IID.ratioInf K (K+2) ∧
    1/(1500*((K:ℝ)+2)) < IID.ratioInf K (K+2) - IID.ratioInf K (K+3) := by
  fail_if_success exact Third.original_drop hk
  exact IID.early hk

example (K T : ℕ) (hk : 1 ≤ K) (ht : K ≤ T) (hu : T ≤ K+2) :
    1/(1000*(T:ℝ))*√((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) ≤
      IID.ratioInf K T - IID.ratioInf K (T+1) := by
  fail_if_success exact IID.two_three.2.2
  exact IID.adjacent_early hk ht hu

example {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (K T : ℕ) :
    IID.seededValue ν K T = IID.ratioInf K T := by
  fail_if_success exact IID.seeded_original ν T K
  exact IID.seeded_original ν K T

example (T K : ℕ) (g : IID.Word T → ℝ) :
    IID.Online T K g ↔ ∃ d : IID.Decisions T, IID.Adapted d K ∧ IID.gain d = g :=
  IID.adapted_iff

example (T : ℕ) (ht : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < IID.ratioInf 2 T - IID.ratioInf 2 (T+1) := by
  fail_if_success exact IID.two_requested ht
  exact IID.two_choice ht

example (T : ℕ) (ht : 2 ≤ T) :
    IID.ratioInf 2 (T+1) < IID.ratioInf 2 T := by
  fail_if_success exact IID.two_decreasing (Nat.le_succ 2)
  exact IID.two_decreasing ht

example (T : ℕ) (ht : 2 ≤ T) :
    (⨅ i : ℕ, IID.ratioInf 2 (2+i)) + 1/(500*(T-1:ℝ)) < IID.ratioInf 2 T :=
  IID.two_limit.2.2 T ht

example (T : ℕ) (ht : 3 ≤ T) :
    1/(100*T*(T-2:ℝ)) < IID.ratioInf 3 T - IID.ratioInf 3 (T+1) := by
  fail_if_success exact IID.three_requested ht
  exact IID.three_choice ht

example (T : ℕ) (ht : 3 ≤ T) :
    IID.ratioInf 3 (T+1) < IID.ratioInf 3 T := by
  fail_if_success exact IID.three_decreasing (Nat.le_succ 3)
  exact IID.three_decreasing ht

example (T : ℕ) (ht : 3 ≤ T) :
    (⨅ i : ℕ, IID.ratioInf 3 (3+i)) +
      (1/(200*(T-2:ℝ)) + 1/(200*(T-1:ℝ))) < IID.ratioInf 3 T :=
  IID.three_limit.2.2 T ht

example (k T : ℕ) (hk : 0 < k) (hn : k ≤ T)
    (h : 10^8*((T:ℝ)+1) ≤ k*((T:ℝ)+1-k)) :
    (71/10000*√(k*((T:ℝ)+1-k)/((T:ℝ)+1))-73/5) / (((T:ℝ)+1-k)*T) <
      IID.ratioInf k T - IID.ratioInf k (T+1) := by
  fail_if_success exact IID.bulk_gap hk hn h
  exact IID.bulk_explicit hk hn h

example (k N : ℕ) (hk : 4 ≤ k) (hn : k+4 ≤ N) :
    Moment.estimate k ((N:ℝ)-k) < k*(1-IID.ratioInf k N) := by
  have larger : k+4 ≤ N+1 := by omega
  fail_if_success exact IID.moment_loss hk larger
  exact IID.moment_loss hk hn

example (k n : ℕ) (hk : 1 ≤ k) (ht : k ≤ n) (hu : n < k+12) :
    1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      IID.ratioInf k n-IID.ratioInf k (n+1) := by
  have weak : n < k+13 := by omega
  fail_if_success exact IID.affine_gap hk ht weak
  exact IID.affine_gap hk ht hu

#check IID.affine_scaled
#check IID.affine_gap
#check IID.affine_seeded
#check IID.affine_finite

example (k n : ℕ) (hk : 0 < k) (ht : k ≤ n)
    (h : 2500*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    (69/10000*Real.sqrt (k*((n:ℝ)+1-k)/((n:ℝ)+1))-32/100) /
        (((n:ℝ)+1-k)*n) < IID.ratioInf k n - IID.ratioInf k (n+1) := by
  have weak : 2499*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  fail_if_success exact IID.heat_bound hk ht weak
  exact IID.heat_bound hk ht h

#check IID.heat_bound
#check IID.heat_seeded
#check IID.heat_decreasing
#check IID.heat_limit

example (T : ℕ) (h : 4 ≤ T) :
    1/(50*T*(T-3:ℝ)) < IID.ratioInf 4 T-IID.ratioInf 4 (T+1) := by
  have weak : 3 ≤ T := by omega
  fail_if_success exact IID.four_choice weak
  exact IID.four_choice h

example (T : ℕ) (h : 4 ≤ T) (u : T ≤ 118) :
    1/(16*T*(T-3:ℝ)) < IID.ratioInf 4 T-IID.ratioInf 4 (T+1) := by
  have weak : T ≤ 119 := by omega
  fail_if_success exact IID.four_finite h weak
  exact IID.four_finite h u

#check IID.four_choice
#check IID.four_finite
#check IID.four_first
#check IID.four_decreasing
#check IID.four_requested
#check IID.four_seeded
#check IID.four_limit

example (k n N : ℕ) (hk : 1 ≤ k) (hn : k < n) (hu : n < N) :
    ∃ d : CurveTransfer.Mass, d.c < 1 ∧ mean d.law = 1 ∧
      (∃ G : CurveTransfer.Output, CurveTransfer.Eligible k n N d G.law) ∧
      0 < CurveTransfer.gainBound k n N d.c ∧
      ∀ F, CurveTransfer.Eligible k n N d F →
        online d.law n k + CurveTransfer.gainBound k n N d.c ≤ online F N k := by
  have weak : n ≤ N := hu.le
  fail_if_success exact CurveTransfer.simultaneous hk hn weak zero_lt_one
  exact CurveTransfer.simultaneous hk hn hu zero_lt_one

#check CurveTransfer.simultaneous
#check CurveTransfer.actual
#check CurveTransfer.no_map

example (k N : ℕ) (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    let c := (k:ℝ)*(1-IID.ratioInf k N)
    Virtual.excess k N ≤ c ∧ c ≤ Virtual.excess k N + Real.sqrt (Virtual.size k N) := by
  have weak : k+1 ≤ N := by omega
  fail_if_success exact (IID.virtual_loss hk weak).2
  exact ⟨(IID.virtual_loss hk hn).2.1, (IID.virtual_loss hk hn).2.2.trans (min_le_right _ _)⟩

#check IID.virtual_loss
#check IID.virtual_seeded
#check IID.virtual_change

example :
    IID.scaledTwo 5 < IID.scaledTwo 6 ∧ IID.scaledTwo 6 > IID.scaledTwo 7 ∧
    IID.scaledTwo 7 > IID.scaledTwo 8 ∧ IID.scaledTwo 8 < IID.scaledTwo 9 :=
  IID.normalized_extrema

#check IID.normalized_extrema
#check IID.normalized_seed
#check IID.high6
#check IID.low8

example (k T : ℕ) (hk : 1 ≤ k) (ht : k ≤ T) :
    IID.ratioInf k T - IID.ratioInf k (T+1) ≤
      2/(T:ℝ)*Real.sqrt ((k:ℝ)/((T+1:ℝ)*(T+1-k))) :=
  IID.score_upper hk ht

#check IID.score_upper
#check IID.score_seeded

example (k T : ℕ) (hk : 1 ≤ k) (ht : k < T) :
    Crossing.Comparison k T (IID.ratioInf k T) (IID.ratioInf k (T+1)) :=
  IID.crossing hk ht

#check IID.crossing
#check IID.crossing_seeded

example (k T : ℕ) (hk : 1 ≤ k) (ht : k ≤ T)
    (hm : 13 ≤ T+1-k) (hu : 8*(T+1-k) ≤ k)
    (h : 57 ≤ T+1-k ∨ 8*(T+1-k)+640 ≤ k) :
    IID.ratioInf k (T+1) < IID.ratioInf k T :=
  IID.coin_decreasing hk ht ⟨hm, hu, h⟩

#check Coin.finite_product
#check Coin.deletion_cost
#check IID.coin_bound
#check IID.coin_seeded
#check IID.coin_decreasing

example (k n : ℕ) (hk : 1 ≤ k) (hn : k+2 ≤ n) :
    IID.difference k n 1 = Virtual.excess k n :=
  IID.additive_exact hk hn

#check Regret.criterion
#check IID.difference_minimum
#check IID.difference_seeded
#check IID.additive_exact

example (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (hx : 130000 ≤ n+1) :
    IID.ratioInf k (n+1) < IID.ratioInf k n :=
  IID.outside_finite hk hn (by unfold Channel.remains; omega)

#check IID.long_bound
#check IID.long_seeded
#check IID.long_limit
#check IID.finite_reduction

example (t : ℕ) (ht : 2 ≤ t) :
    1/(400*(t:ℝ))*Real.sqrt (2/(((t:ℝ)+1)*((t:ℝ)+1-2))) <
      IID.ratioInf 2 t-IID.ratioInf 2 (t+1) :=
  IID.two_scaled ht

#check IID.outer_gap
#check IID.outer_seeded
#check IID.two_scaled
#check Reach.allowed_rectangle

#check Gate.finite_bound
#check Gate.poisson_bound
#check Gate.envelope

#check Tilt.original
#check Tilt.seeded
#check Tilt.Profile.line_free
#check Tilt.positive_debit
#check Tilt.false_test

#check Polar.comparison
#check Polar.Charge.dual
#check Polar.Charge.attained
#check Polar.attained
#check Polar.original
#check Polar.seeded
#check Polar.root_test
#check Polar.counter32
#check Polar.counter34
#check Polar.failure
#check Polar.lower160
#check Polar.separator160
#check Polar.price160
#check Polar.actual160

#check IID.restrict_weak
#check IID.outer_strict
#check IID.outer_private
#check IID.polynomial_reduction
#check IID.strict_or_rejected
#check IID.seeded_or_rejected
#check Margin.number_of_pairs
#check Margin.necessary

#check Affine.Grid.classify
#check IID.through_seventeen
#check IID.through_seventeen_seeded
#check Boundary.first_margin
#check Boundary.first_loss
#check Geom.finite
#check Geom.uniform
#check Geom.comparison
#check Geom.comparison_seeded

#check IID.rescaled
#check IID.rescaled_seeded
#check IID.rescaled_reduction
#check IID.outside_window
#check IID.rescaled_limit
#check Dilation.old_test_fails
#check Dilation.source22
#check Dilation.certified
#check Dilation.scaled

#check IID.skew_bound
#check IID.skew_seeded
#check IID.skew_decreasing
#check IID.skew_limit
#check IID.skew_long
#check IID.skew_long_seeded
#check IID.skew_outside
#check IID.skew_reduction
#check Skew.strong
#check Skew.card_residual
#check Skew.ends
#check Skew.limits

#check Rank.coupling
#check Rank.seeded
#check Rank.probabilities
#check Rank.distance_bounds
#check Rank.improvement

#check Turn.below
#check Turn.above
#check Turn.late_avg
#check Turn.persists
#check Turn.obstruction
#check Turn.comparison

#check Height.retained_inf
#check Height.comparison
#check Height.approximate
#check Height.strict_under_cap
#check Height.small
#check Height.large
#check Height.two_explicit
#check Height.two_randomized

#check IID.moment_loss
#check IID.moment_seeded
#check IID.dual_every_law
#check Moment.deletion

#check Match.ratio_classification
#check Match.strict_increase
#check Match.fixed

#check IID.bulk_explicit
#check IID.bulk_gap
#check IID.bulk_rational
#check IID.bulk_decreasing
#check IID.bulk_seeded
#check IID.bulk_limit

#check IID.three_choice
#check IID.three_decreasing
#check IID.three_seeded
#check IID.three_limit
#check IID.three_requested
#check Trio.estimates
#check Trio.checked
#check Strip.complete

#check IID.two_choice
#check IID.two_decreasing
#check IID.two_seeded
#check IID.two_limit
#check IID.two_requested
#check Pair.original_tail
#check Band.estimates
#check Band.checked
#check Pair.pieces_checked
#check IID.adapted_iff
#check IID.seeded_optimal
#check IID.seeded_early
#check IID.early
#check IID.adjacent_early
#check First.original_drop
#check Second.original_drop
#check Third.original_drop
#check Beta.fourth
#check IID.original
#check IID.randomized_bound
#check IID.original_transfer
#check Threshold.Maximizer.sharp
#check Threshold.calibrated
#check Threshold.pooled_schedule
#check simultaneous_transfer
#check Calibration.tail_identity
#check first_step
#check Three.enclosure
#check Three.second_step
#check priced_transfer
#check Dual.root
#check Ledger.tables
#check limit_corollary

#print axioms Prophet58.Beta.benchmark
#print axioms Prophet58.Beta.split_benchmark
#print axioms Prophet58.Beta.slice_split
#print axioms Prophet58.beta_target
#print axioms Prophet58.online_full
#print axioms Prophet58.prophet_max
#print axioms Prophet58.row_value
#print axioms Prophet58.realized_root
#print axioms Prophet58.val_from_allocation
#print axioms Prophet58.transfer
#print axioms Prophet58.mark
#print axioms Prophet58.exact_masses
#print axioms Prophet58.stopped
#print axioms Prophet58.stopped_bound
#print axioms Prophet58.moment_test
#print axioms Prophet58.reference_eq
#print axioms Prophet58.deficit_test
#print axioms Prophet58.charge
#print axioms Prophet58.cost_le
#print axioms Prophet58.jump_bound
#print axioms Prophet58.rounded_step
#print axioms Prophet58.finite_action
#print axioms Prophet58.budget_shift
#print axioms Prophet58.triangular
#print axioms Prophet58.Q_payment
#print axioms Prophet58.time_envelope
#print axioms Prophet58.curvature_bound
#print axioms Prophet58.bern_identity
#print axioms Prophet58.bern_jensen
#print axioms Prophet58.restrict_piece
#print axioms Prophet58.trim
#print axioms Prophet58.Dual.integrated
#print axioms Prophet58.Dual.shared
#print axioms Prophet58.Dual.telescope
#print axioms Prophet58.Dual.root
#print axioms Prophet58.Ledger.verified0
#print axioms Prophet58.Ledger.verified1
#print axioms Prophet58.Ledger.verified2
#print axioms Prophet58.Ledger.verified5
#print axioms Prophet58.Ledger.verified16
#print axioms Prophet58.Ledger.checked_regions
#print axioms Prophet58.Ledger.bounded
#print axioms Prophet58.Ledger.continuous_regions
#print axioms Prophet58.Ledger.tables
#print axioms Prophet58.one_rejection
#print axioms Prophet58.first_step
#print axioms Prophet58.Example.fixed_law_reversal
#print axioms Prophet58.Ternary.fixed_law_increase
#print axioms Prophet58.Three.all_laws
#print axioms Prophet58.Three.unit_mean
#print axioms Prophet58.Three.direct
#print axioms Prophet58.Three.enclosure
#print axioms Prophet58.Three.second_step
#print axioms Prophet58.requested_pos
#print axioms Prophet58.priced_transfer
#print axioms Prophet58.limit_corollary
#print axioms Prophet58.Threshold.Optimal.arbitrary
#print axioms Prophet58.Threshold.Optimal.strict
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.Threshold.extend_image
#print axioms Prophet58.Threshold.balanced
#print axioms Prophet58.Threshold.Positive.represent
#print axioms Prophet58.Threshold.Matched.live_rate
#print axioms Prophet58.Threshold.Matched.cap_strict
#print axioms Prophet58.Threshold.Matched.total
#print axioms Prophet58.Threshold.interchange
#print axioms Prophet58.Threshold.lower_inf
#print axioms Prophet58.Threshold.Sample.initial_segment
#print axioms Prophet58.Threshold.Sample.bellman
#print axioms Prophet58.Threshold.Maximizer.online_root
#print axioms Prophet58.Threshold.Maximizer.sharp
#print axioms Prophet58.Threshold.calibrated
#print axioms Prophet58.Threshold.pooled_schedule
#print axioms Prophet58.calibration
#print axioms Prophet58.Calibration.positive_margin
#print axioms Prophet58.simultaneous_transfer
#print axioms Prophet58.Calibration.forced_mass
#print axioms Prophet58.Calibration.tail_identity
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.randomized_bound
#print axioms Prophet58.IID.greatest
#print axioms Prophet58.IID.offline
#print axioms Prophet58.IID.topK
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.first_drop
#print axioms Prophet58.IID.two_three
#print axioms Prophet58.IID.original_transfer
#print axioms Prophet58.Beta.log_mean
#print axioms Prophet58.Beta.entropy
#print axioms Prophet58.Beta.half
#print axioms Prophet58.Beta.fourth
#print axioms Prophet58.Second.two_cost
#print axioms Prophet58.Second.geom_two
#print axioms Prophet58.Second.exp_obstacle
#print axioms Prophet58.Second.quarter_test
#print axioms Prophet58.Second.tilt_test
#print axioms Prophet58.Second.loss
#print axioms Prophet58.Second.slack
#print axioms Prophet58.Second.drop
#print axioms Prophet58.Second.original_drop
#print axioms Prophet58.First.original_drop
#print axioms Prophet58.Third.firstResidual_nn
#print axioms Prophet58.Third.secondResidual_nn
#print axioms Prophet58.Third.lastResidual_nn
#print axioms Prophet58.Third.three_cost
#print axioms Prophet58.Third.one_slot
#print axioms Prophet58.Third.geom_three
#print axioms Prophet58.Third.form
#print axioms Prophet58.Third.factor
#print axioms Prophet58.Third.Hbound
#print axioms Prophet58.Third.test_one
#print axioms Prophet58.Third.test_two
#print axioms Prophet58.Third.exp_obstacle
#print axioms Prophet58.Third.test
#print axioms Prophet58.Third.loss_one
#print axioms Prophet58.Third.loss_two
#print axioms Prophet58.Third.loss
#print axioms Prophet58.Third.slack
#print axioms Prophet58.Third.drop
#print axioms Prophet58.Third.original_drop
#print axioms Prophet58.IID.early
#print axioms Prophet58.IID.adjacent_early
#print axioms Prophet58.IID.Adapted.online_rule
#print axioms Prophet58.IID.Online.recovered
#print axioms Prophet58.IID.adapted_iff
#print axioms Prophet58.IID.rewards_eq
#print axioms Prophet58.IID.decision_optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.seeded_early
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

#print axioms Prophet58.Bulk.residual_lower
#print axioms Prophet58.Bulk.peak_bound
#print axioms Prophet58.Bulk.mills_step
#print axioms Prophet58.Bulk.edge_bound
#print axioms Prophet58.Bulk.moment
#print axioms Prophet58.Bulk.deficit_bound
#print axioms Prophet58.Bulk.Normal.endpoints
#print axioms Prophet58.Bulk.Normal.support
#print axioms Prophet58.Bulk.Normal.profile
#print axioms Prophet58.Bulk.passed
#print axioms Prophet58.Bulk.rational_profile
#print axioms Prophet58.Bulk.clock_max
#print axioms Prophet58.Bulk.clock_step
#print axioms Prophet58.Bulk.balance
#print axioms Prophet58.Bulk.combine
#print axioms Prophet58.Bulk.walk
#print axioms Prophet58.Bulk.root_bound
#print axioms Prophet58.Bulk.second
#print axioms Prophet58.Bulk.pooled
#print axioms Prophet58.Bulk.cost_bound
#print axioms Prophet58.Bulk.effective_margin
#print axioms Prophet58.Bulk.explicit
#print axioms Prophet58.Bulk.compare
#print axioms Prophet58.Bulk.increment_bound
#print axioms Prophet58.Bulk.improved
#print axioms Prophet58.IID.bulk_explicit
#print axioms Prophet58.IID.bulk_gap
#print axioms Prophet58.IID.bulk_decreasing
#print axioms Prophet58.IID.bulk_rational
#print axioms Prophet58.IID.bulk_seeded
#print axioms Prophet58.IID.bulk_limit

#print axioms Prophet58.Match.Matches.equal
#print axioms Prophet58.Match.factor
#print axioms Prophet58.Match.Offer.high_only
#print axioms Prophet58.Match.Offer.improved
#print axioms Prophet58.Match.separation
#print axioms Prophet58.Match.group
#print axioms Prophet58.Match.choose_constants
#print axioms Prophet58.Match.existence
#print axioms Prophet58.Match.Point.solution
#print axioms Prophet58.Match.Point.comparison
#print axioms Prophet58.Match.Point.strict
#print axioms Prophet58.Match.obstruction
#print axioms Prophet58.Match.characterization
#print axioms Prophet58.Match.ratio_classification
#print axioms Prophet58.Match.strict_increase
#print axioms Prophet58.Match.Offer.layers
#print axioms Prophet58.Match.Offer.contracts
#print axioms Prophet58.Match.fixed

#print axioms Prophet58.Calibration.tilt
#print axioms Prophet58.Dual.table_supports
#print axioms Prophet58.Dual.odds_line
#print axioms Prophet58.Dual.slice_concave
#print axioms Prophet58.Dual.due_lower
#print axioms Prophet58.Dual.integrable_height
#print axioms Prophet58.Dual.total_slice
#print axioms Prophet58.Dual.due_integral
#print axioms Prophet58.Dual.tree_integral
#print axioms Prophet58.Dual.lower
#print axioms Prophet58.Dual.upper
#print axioms Prophet58.Dual.comparison
#print axioms Prophet58.Dual.all_laws
#print axioms Prophet58.IID.dual_every_law
#print axioms Prophet58.Moment.Jet.round
#print axioms Prophet58.Moment.Jet.Fits.mul
#print axioms Prophet58.Moment.Jet.Fits.inverse
#print axioms Prophet58.Moment.Jet.valid_chain
#print axioms Prophet58.Moment.Jet.sound
#print axioms Prophet58.Moment.Jet.shape_ok
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.Moment.Jet.domain
#print axioms Prophet58.Moment.under
#print axioms Prophet58.Moment.upper_series
#print axioms Prophet58.Moment.adjusted
#print axioms Prophet58.Moment.central
#print axioms Prophet58.Moment.expand
#print axioms Prophet58.Moment.last
#print axioms Prophet58.Moment.Chain.identity
#print axioms Prophet58.Moment.Chain.step
#print axioms Prophet58.Moment.Chain.flow_step
#print axioms Prophet58.Moment.Chain.sum_bound
#print axioms Prophet58.Moment.simple
#print axioms Prophet58.Moment.moment
#print axioms Prophet58.Moment.loss
#print axioms Prophet58.Moment.estimate_bound
#print axioms Prophet58.Moment.original_loss
#print axioms Prophet58.Moment.verified_bound
#print axioms Prophet58.Moment.deletion
#print axioms Prophet58.IID.moment_loss
#print axioms Prophet58.IID.moment_seeded

#print axioms Prophet58.Calibration.comparison
#print axioms Prophet58.Band.checked00
#print axioms Prophet58.Trio.checked00
#print axioms Prophet58.First.drop
#print axioms Prophet58.Affine.convex
#print axioms Prophet58.Affine.lift_pair
#print axioms Prophet58.Affine.shift
#print axioms Prophet58.Affine.crossing
#print axioms Prophet58.Affine.propagate
#print axioms Prophet58.Affine.parametrization
#print axioms Prophet58.Affine.origin
#print axioms Prophet58.Affine.Program.envelope
#print axioms Prophet58.Affine.Program.bound
#print axioms Prophet58.Affine.stencil.tested
#print axioms Prophet58.Affine.interpolate_test
#print axioms Prophet58.Affine.one_knot
#print axioms Prophet58.Affine.free_bound
#print axioms Prophet58.Affine.Grid.Data.pass
#print axioms Prophet58.Affine.Grid.Data.usable
#print axioms Prophet58.Affine.Grid.Data.total
#print axioms Prophet58.Affine.next_rejection
#print axioms Prophet58.Affine.next_selection
#print axioms Prophet58.Affine.tail_anti
#print axioms Prophet58.Affine.tail_mono
#print axioms Prophet58.Affine.Grid.exact_mass
#print axioms Prophet58.Affine.Grid.integral_price
#print axioms Prophet58.Affine.Grid.cutoff
#print axioms Prophet58.Affine.Grid.cost_bound
#print axioms Prophet58.Affine.allowed_mono
#print axioms Prophet58.Affine.Grid.margin_bound
#print axioms Prophet58.Affine.Grid.margin_all
#print axioms Prophet58.Affine.Grid.second
#print axioms Prophet58.Affine.Grid.third
#print axioms Prophet58.Affine.transfer
#print axioms Prophet58.Affine.pairwise_gap
#print axioms Prophet58.Affine.two
#print axioms Prophet58.Affine.three
#print axioms Prophet58.Affine.Grid.apply_span
#print axioms Prophet58.Affine.Grid.join
#print axioms Prophet58.Affine.Grid.assemble
#print axioms Prophet58.Affine.Grid.cover_all
#print axioms Prophet58.Affine.original
#print axioms Prophet58.Affine.segment
#print axioms Prophet58.Affine.initial
#print axioms Prophet58.IID.affine_scaled
#print axioms Prophet58.IID.affine_gap
#print axioms Prophet58.IID.affine_seeded
#print axioms Prophet58.IID.affine_finite

#print axioms Prophet58.Bulk.area_le
#print axioms Prophet58.Heat.order
#print axioms Prophet58.Heat.upper2
#print axioms Prophet58.Heat.upper4
#print axioms Prophet58.Heat.call_v
#print axioms Prophet58.Heat.phi_v
#print axioms Prophet58.Heat.slope_bound
#print axioms Prophet58.Heat.bend_bound
#print axioms Prophet58.Heat.terminal
#print axioms Prophet58.Heat.density_step
#print axioms Prophet58.Heat.spatial
#print axioms Prophet58.Heat.recent
#print axioms Prophet58.Heat.temporal
#print axioms Prophet58.Heat.cubic
#print axioms Prophet58.Heat.fourth
#print axioms Prophet58.Heat.skew
#print axioms Prophet58.Heat.one_step
#print axioms Prophet58.Heat.two_steps
#print axioms Prophet58.Heat.cap_gradient
#print axioms Prophet58.Heat.excess
#print axioms Prophet58.Heat.mult_bounds
#print axioms Prophet58.Heat.level_step
#print axioms Prophet58.Heat.reserve_change
#print axioms Prophet58.Heat.init_width
#print axioms Prophet58.Heat.root_cost
#print axioms Prophet58.Heat.slack
#print axioms Prophet58.Heat.central_step
#print axioms Prophet58.Heat.fourth_central
#print axioms Prophet58.Heat.hinge
#print axioms Prophet58.Heat.tariff
#print axioms Prophet58.Heat.price_bound
#print axioms Prophet58.Heat.pool
#print axioms Prophet58.Heat.local_comparison
#print axioms Prophet58.Heat.step
#print axioms Prophet58.Heat.obstacle
#print axioms Prophet58.Heat.walk
#print axioms Prophet58.Heat.loss_bound
#print axioms Prophet58.Heat.cost_bound
#print axioms Prophet58.Heat.margin
#print axioms Prophet58.Heat.explicit
#print axioms Prophet58.Heat.result
#print axioms Prophet58.Heat.persist
#print axioms Prophet58.Heat.budgets
#print axioms Prophet58.Heat.move
#print axioms Prophet58.Heat.correct_step
#print axioms Prophet58.Heat.window_zero
#print axioms Prophet58.Heat.conclusion
#print axioms Prophet58.IID.heat_bound
#print axioms Prophet58.IID.heat_seeded
#print axioms Prophet58.IID.heat_decreasing
#print axioms Prophet58.IID.heat_limit

#print axioms Prophet58.Quart.mass_deriv
#print axioms Prophet58.Quart.moment_deriv
#print axioms Prophet58.Quart.square_deriv
#print axioms Prophet58.Quart.second_hinge
#print axioms Prophet58.Quart.mass_formula
#print axioms Prophet58.Quart.take_formula
#print axioms Prophet58.Quart.valid
#print axioms Prophet58.Quart.difference
#print axioms Prophet58.Quart.pieces
#print axioms Prophet58.Quart.sum_eq
#print axioms Prophet58.Quart.Flow.induct
#print axioms Prophet58.Quart.charges
#print axioms Prophet58.Quart.tile_credit
#print axioms Prophet58.Quart.materialize
#print axioms Prophet58.Quart.shifted
#print axioms Prophet58.Quart.payment_lower
#print axioms Prophet58.Quart.payment_upper
#print axioms Prophet58.Quart.budget
#print axioms Prophet58.Quart.cut_budget
#print axioms Prophet58.Quart.lower
#print axioms Prophet58.Quart.upper
#print axioms Prophet58.Quart.estimates
#print axioms Prophet58.Quart.enclose
#print axioms Prophet58.Quart.separation
#print axioms Prophet58.Quart.checked
#print axioms Prophet58.Quart.initial
#print axioms Prophet58.Quart.compare
#print axioms Prophet58.Rebate.short_jump
#print axioms Prophet58.Rebate.spatial
#print axioms Prophet58.Rebate.unit_price
#print axioms Prophet58.Rebate.terminal
#print axioms Prophet58.Rebate.discounted
#print axioms Prophet58.Rebate.excess_bound
#print axioms Prophet58.Rebate.cost_test
#print axioms Prophet58.Rebate.vertex
#print axioms Prophet58.Rebate.verified.tests
#print axioms Prophet58.Rebate.verified.conv
#print axioms Prophet58.Rebate.cap_form
#print axioms Prophet58.Rebate.Model.boundary
#print axioms Prophet58.Rebate.Model.root
#print axioms Prophet58.Rebate.clock_lower
#print axioms Prophet58.Rebate.gate
#print axioms Prophet58.Rebate.local_prices
#print axioms Prophet58.Rebate.Model.interior
#print axioms Prophet58.Rebate.admissible
#print axioms Prophet58.Rebate.Model.walk
#print axioms Prophet58.Rebate.complete
#print axioms Prophet58.Rebate.net_bound
#print axioms Prophet58.Rebate.allocation
#print axioms Prophet58.Rebate.floor_estimate
#print axioms Prophet58.Rebate.loss
#print axioms Prophet58.Rebate.bracket_fee
#print axioms Prophet58.Rebate.beta_bound
#print axioms Prophet58.Rebate.pooled
#print axioms Prophet58.Rebate.slack
#print axioms Prophet58.Rebate.beyond
#print axioms Prophet58.Rebate.drop
#print axioms Prophet58.Rebate.difference
#print axioms Prophet58.Rebate.long_run
#print axioms Prophet58.IID.four_choice
#print axioms Prophet58.IID.four_finite
#print axioms Prophet58.IID.four_first
#print axioms Prophet58.IID.four_decreasing
#print axioms Prophet58.IID.four_requested
#print axioms Prophet58.IID.four_seeded
#print axioms Prophet58.IID.four_limit

#print axioms Prophet58.Threshold.supply_limit
#print axioms Prophet58.Threshold.rows
#print axioms Prophet58.CurveTransfer.Mass.mean_one
#print axioms Prophet58.CurveTransfer.Mass.high
#print axioms Prophet58.CurveTransfer.Mass.layers
#print axioms Prophet58.CurveTransfer.Mass.exact_supply
#print axioms Prophet58.CurveTransfer.Mass.curve_eq
#print axioms Prophet58.CurveTransfer.linear
#print axioms Prophet58.CurveTransfer.Mass.lift_bound
#print axioms Prophet58.CurveTransfer.Mass.partition
#print axioms Prophet58.CurveTransfer.radii
#print axioms Prophet58.CurveTransfer.eventually_one
#print axioms Prophet58.CurveTransfer.approaches
#print axioms Prophet58.CurveTransfer.near
#print axioms Prophet58.CurveTransfer.idle
#print axioms Prophet58.CurveTransfer.step
#print axioms Prophet58.CurveTransfer.late
#print axioms Prophet58.CurveTransfer.early
#print axioms Prophet58.CurveTransfer.run
#print axioms Prophet58.CurveTransfer.positive
#print axioms Prophet58.CurveTransfer.fee_pos
#print axioms Prophet58.CurveTransfer.get_point
#print axioms Prophet58.CurveTransfer.actions
#print axioms Prophet58.CurveTransfer.cap_supply
#print axioms Prophet58.CurveTransfer.rate_pos
#print axioms Prophet58.CurveTransfer.rate_lt
#print axioms Prophet58.CurveTransfer.rate_eq
#print axioms Prophet58.CurveTransfer.room_pos
#print axioms Prophet58.CurveTransfer.room_lt
#print axioms Prophet58.CurveTransfer.bill_eq
#print axioms Prophet58.CurveTransfer.separation
#print axioms Prophet58.CurveTransfer.obstruction
#print axioms Prophet58.CurveTransfer.cap_strict
#print axioms Prophet58.CurveTransfer.cap_slots
#print axioms Prophet58.CurveTransfer.cap_time
#print axioms Prophet58.CurveTransfer.cap_longer
#print axioms Prophet58.CurveTransfer.cap_lower
#print axioms Prophet58.CurveTransfer.scaled_cap
#print axioms Prophet58.CurveTransfer.solve
#print axioms Prophet58.CurveTransfer.Output.mass
#print axioms Prophet58.CurveTransfer.Output.nn
#print axioms Prophet58.CurveTransfer.Output.mean_eq
#print axioms Prophet58.CurveTransfer.Output.freq_eq
#print axioms Prophet58.CurveTransfer.Output.areas
#print axioms Prophet58.CurveTransfer.Output.payoff
#print axioms Prophet58.CurveTransfer.Output.benchmark
#print axioms Prophet58.CurveTransfer.Output.curve
#print axioms Prophet58.CurveTransfer.middle_ge
#print axioms Prophet58.CurveTransfer.cut_balance
#print axioms Prophet58.CurveTransfer.cut_range
#print axioms Prophet58.CurveTransfer.high_end
#print axioms Prophet58.CurveTransfer.low_end
#print axioms Prophet58.CurveTransfer.encoded
#print axioms Prophet58.CurveTransfer.exists_output
#print axioms Prophet58.CurveTransfer.uniform
#print axioms Prophet58.CurveTransfer.gain_pos
#print axioms Prophet58.CurveTransfer.simultaneous
#print axioms Prophet58.CurveTransfer.individual_eq
#print axioms Prophet58.CurveTransfer.actual
#print axioms Prophet58.CurveTransfer.no_map

#print axioms Prophet58.Virtual.zero_mass
#print axioms Prophet58.Virtual.point_mass
#print axioms Prophet58.Virtual.blend_mass
#print axioms Prophet58.Virtual.node_mass
#print axioms Prophet58.Virtual.total_mass
#print axioms Prophet58.Virtual.Plan.mass
#print axioms Prophet58.Virtual.Plan.length
#print axioms Prophet58.Virtual.Mass.sub
#print axioms Prophet58.Virtual.Mass.const
#print axioms Prophet58.Virtual.Mass.mono
#print axioms Prophet58.Virtual.Plan.uniform
#print axioms Prophet58.Virtual.Plan.online_bound
#print axioms Prophet58.Virtual.Plan.layers
#print axioms Prophet58.Virtual.Plan.guarantee
#print axioms Prophet58.Virtual.Units.sq_le
#print axioms Prophet58.Virtual.Units.variance
#print axioms Prophet58.Virtual.Units.slope
#print axioms Prophet58.Virtual.Units.radius
#print axioms Prophet58.Virtual.Units.range
#print axioms Prophet58.Virtual.Mass.young
#print axioms Prophet58.Virtual.truncate_sq
#print axioms Prophet58.Virtual.included
#print axioms Prophet58.Virtual.time_estimate
#print axioms Prophet58.Virtual.center
#print axioms Prophet58.Virtual.live_level
#print axioms Prophet58.Virtual.Test.label
#print axioms Prophet58.Virtual.affine_avg
#print axioms Prophet58.Virtual.Test.pool
#print axioms Prophet58.Virtual.id_test
#print axioms Prophet58.Virtual.sq_test
#print axioms Prophet58.Virtual.cut_test
#print axioms Prophet58.Virtual.Below.mean
#print axioms Prophet58.Virtual.Below.layers
#print axioms Prophet58.Virtual.variance_beta
#print axioms Prophet58.Virtual.extend_plan
#print axioms Prophet58.Virtual.Plan.past_nonneg
#print axioms Prophet58.Virtual.cost_record
#print axioms Prophet58.Virtual.lower
#print axioms Prophet58.Virtual.fixed_plan
#print axioms Prophet58.Virtual.cap_le_slots
#print axioms Prophet58.Virtual.fixed_guarantee
#print axioms Prophet58.Virtual.plain_inequality
#print axioms Prophet58.Virtual.spread_control
#print axioms Prophet58.Virtual.static
#print axioms Prophet58.Virtual.compatible
#print axioms Prophet58.Virtual.bound_plan
#print axioms Prophet58.Virtual.bound_record
#print axioms Prophet58.Virtual.upper
#print axioms Prophet58.Virtual.nonnegative
#print axioms Prophet58.Virtual.comparison
#print axioms Prophet58.Virtual.parameters
#print axioms Prophet58.Virtual.exact_size
#print axioms Prophet58.Virtual.exact_excess
#print axioms Prophet58.Virtual.finite
#print axioms Prophet58.IID.virtual_loss
#print axioms Prophet58.IID.virtual_seeded
#print axioms Prophet58.IID.virtual_change

#print axioms Prophet58.Band.upper
#print axioms Prophet58.Band.lower
#print axioms Prophet58.Difference.ratio
#print axioms Prophet58.Difference.at5
#print axioms Prophet58.Difference.at6
#print axioms Prophet58.Difference.at7
#print axioms Prophet58.Difference.at8
#print axioms Prophet58.Difference.at9
#print axioms Prophet58.Difference.at10
#print axioms Prophet58.IID.turn5
#print axioms Prophet58.IID.turn6
#print axioms Prophet58.IID.turn7
#print axioms Prophet58.IID.turn8
#print axioms Prophet58.IID.turn9
#print axioms Prophet58.IID.normalized_extrema
#print axioms Prophet58.IID.high6
#print axioms Prophet58.IID.low8
#print axioms Prophet58.IID.normalized_seed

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

#print axioms Prophet58.Regret.mean_le
#print axioms Prophet58.Regret.bounded_gaps
#print axioms Prophet58.Regret.zero_le
#print axioms Prophet58.Regret.test
#print axioms Prophet58.Regret.level_one
#print axioms Prophet58.Regret.level_zero
#print axioms Prophet58.Regret.integral_one
#print axioms Prophet58.Regret.Profile.step_upper
#print axioms Prophet58.Regret.Profile.step_nn
#print axioms Prophet58.Regret.Profile.step_mono
#print axioms Prophet58.Regret.Profile.total_step
#print axioms Prophet58.Regret.Profile.last_node
#print axioms Prophet58.Regret.Profile.sample_total
#print axioms Prophet58.Regret.Profile.mean
#print axioms Prophet58.Regret.Profile.online_upper
#print axioms Prophet58.Regret.Profile.step_bound
#print axioms Prophet58.Regret.Profile.sample_bounded
#print axioms Prophet58.Regret.Profile.minor_cont
#print axioms Prophet58.Regret.Profile.minor_range
#print axioms Prophet58.Regret.Profile.minor_bound
#print axioms Prophet58.Regret.Profile.minor_point
#print axioms Prophet58.Regret.Profile.bound
#print axioms Prophet58.Regret.pool_layers
#print axioms Prophet58.Regret.after_le
#print axioms Prophet58.Regret.weak_law
#print axioms Prophet58.Regret.weak
#print axioms Prophet58.Regret.roof_mono
#print axioms Prophet58.Regret.capped_profile
#print axioms Prophet58.Regret.negative
#print axioms Prophet58.Regret.dual
#print axioms Prophet58.Regret.scale_pool
#print axioms Prophet58.Regret.cap_dual
#print axioms Prophet58.Regret.payable_cap
#print axioms Prophet58.Regret.cofinal
#print axioms Prophet58.Regret.balance
#print axioms Prophet58.Regret.ordered
#print axioms Prophet58.Regret.moments
#print axioms Prophet58.Regret.avg_unit
#print axioms Prophet58.Regret.avg_total
#print axioms Prophet58.Regret.linear
#print axioms Prophet58.Regret.on_cells
#print axioms Prophet58.Regret.support
#print axioms Prophet58.Regret.entry
#print axioms Prophet58.Regret.realization
#print axioms Prophet58.Regret.Allocation.rates_in
#print axioms Prophet58.Regret.Allocation.local_mean
#print axioms Prophet58.Regret.Allocation.compute
#print axioms Prophet58.Regret.attain
#print axioms Prophet58.Regret.minimum
#print axioms Prophet58.Regret.records
#print axioms Prophet58.Regret.excess
#print axioms Prophet58.Regret.no_gap
#print axioms Prophet58.Regret.ratio
#print axioms Prophet58.Regret.criterion
#print axioms Prophet58.IID.difference_eq
#print axioms Prophet58.IID.difference_minimum
#print axioms Prophet58.IID.difference_seeded
#print axioms Prophet58.IID.additive_exact

#print axioms Prophet58.Affine.Grid.tail13_ok
#print axioms Prophet58.Affine.Grid.tail13_root
#print axioms Prophet58.Affine.Grid.tail14_ok
#print axioms Prophet58.Affine.Grid.tail14_root
#print axioms Prophet58.Affine.Grid.tail_span
#print axioms Prophet58.Affine.Grid.tail_drop
#print axioms Prophet58.Channel.base_pos
#print axioms Prophet58.Channel.quotient_succ
#print axioms Prophet58.Channel.odds_factor
#print axioms Prophet58.Channel.quotient_step
#print axioms Prophet58.Channel.weighted_moment
#print axioms Prophet58.Channel.bill
#print axioms Prophet58.Channel.time_limit
#print axioms Prophet58.Channel.arg_eq
#print axioms Prophet58.Channel.arg_log
#print axioms Prophet58.Channel.arg_gate
#print axioms Prophet58.Channel.gate_line
#print axioms Prophet58.Channel.gate_one
#print axioms Prophet58.Channel.mix_gate
#print axioms Prophet58.Channel.exp_step
#print axioms Prophet58.Channel.slow_step
#print axioms Prophet58.Channel.long_step
#print axioms Prophet58.IID.long_bound
#print axioms Prophet58.IID.long_seeded
#print axioms Prophet58.IID.long_limit
#print axioms Prophet58.IID.outside_finite
#print axioms Prophet58.IID.finite_reduction
#print axioms Prophet58.Channel.charge_sum
#print axioms Prophet58.Channel.charge_nn
#print axioms Prophet58.Channel.charge_eq
#print axioms Prophet58.Channel.distribute
#print axioms Prophet58.Channel.time_deduction
#print axioms Prophet58.Channel.comparison
#print axioms Prophet58.Channel.comparison_div
#print axioms Prophet58.Channel.jump_le
#print axioms Prophet58.Channel.legal
#print axioms Prophet58.Channel.power_nonneg
#print axioms Prophet58.Channel.cancel_mesh
#print axioms Prophet58.Channel.Legal.inner_control
#print axioms Prophet58.Channel.Legal.control
#print axioms Prophet58.Channel.quad_mono
#print axioms Prophet58.Channel.quad_constant
#print axioms Prophet58.Channel.located
#print axioms Prophet58.Channel.on_cell
#print axioms Prophet58.Channel.inc_succ
#print axioms Prophet58.Channel.Bent.lower
#print axioms Prophet58.Channel.affine_lower
#print axioms Prophet58.Channel.Bent.line
#print axioms Prophet58.Channel.express
#print axioms Prophet58.Channel.Bent.support
#print axioms Prophet58.Channel.checked
#print axioms Prophet58.Channel.Data00.checked
#print axioms Prophet58.Channel.Data01.checked
#print axioms Prophet58.Channel.Data02.checked
#print axioms Prophet58.Channel.Data03.checked
#print axioms Prophet58.Channel.Data04.checked
#print axioms Prophet58.Channel.Data05.checked
#print axioms Prophet58.Channel.Data06.checked
#print axioms Prophet58.Channel.Data07.checked
#print axioms Prophet58.Channel.Data08.checked
#print axioms Prophet58.Channel.Data09.checked
#print axioms Prophet58.Channel.Data10.checked
#print axioms Prophet58.Channel.Data11.checked
#print axioms Prophet58.Channel.Data12.checked
#print axioms Prophet58.Channel.Data13.checked
#print axioms Prophet58.Channel.Data14.checked
#print axioms Prophet58.Channel.Data15.checked
#print axioms Prophet58.Channel.Data16.checked
#print axioms Prophet58.Channel.Data17.checked
#print axioms Prophet58.Channel.Data18.checked
#print axioms Prophet58.Channel.Data19.checked
#print axioms Prophet58.Channel.Data20.checked
#print axioms Prophet58.Channel.Data21.checked
#print axioms Prophet58.Channel.Data22.checked
#print axioms Prophet58.Channel.Data23.checked
#print axioms Prophet58.Channel.Data24.checked
#print axioms Prophet58.Channel.Data25.checked
#print axioms Prophet58.Channel.Data26.checked
#print axioms Prophet58.Channel.Data27.checked
#print axioms Prophet58.Channel.Data28.checked
#print axioms Prophet58.Channel.Data29.checked
#print axioms Prophet58.Channel.body_weight
#print axioms Prophet58.Channel.shift_weight
#print axioms Prophet58.Channel.pool_bound
#print axioms Prophet58.Channel.pay_bound
#print axioms Prophet58.Channel.moment_positive
#print axioms Prophet58.Channel.moment_zero
#print axioms Prophet58.Channel.moment_step
#print axioms Prophet58.Channel.radix_pos
#print axioms Prophet58.Channel.radix_eq
#print axioms Prophet58.Channel.pos_zero
#print axioms Prophet58.Channel.pos_step
#print axioms Prophet58.Channel.reconstruct
#print axioms Prophet58.Channel.divide
#print axioms Prophet58.Channel.digit_lt
#print axioms Prophet58.Channel.digit_shift
#print axioms Prophet58.Channel.pos_add
#print axioms Prophet58.Channel.add_digit
#print axioms Prophet58.Channel.pos_scale
#print axioms Prophet58.Channel.scale_digit
#print axioms Prophet58.Channel.pos_sub
#print axioms Prophet58.Channel.sub_digit
#print axioms Prophet58.Channel.edge
#print axioms Prophet58.Channel.edge_margin
#print axioms Prophet58.Channel.factor_pos
#print axioms Prophet58.Channel.Walk.nonnegative
#print axioms Prophet58.Channel.Walk.terminal
#print axioms Prophet58.Channel.Walk.step
#print axioms Prophet58.Channel.Walk.envelope
#print axioms Prophet58.Channel.Legal.active
#print axioms Prophet58.Channel.Legal.elapsed
#print axioms Prophet58.Channel.Legal.factor
#print axioms Prophet58.Channel.face_d
#print axioms Prophet58.Channel.Legal.corrected
#print axioms Prophet58.Channel.Legal.ordered
#print axioms Prophet58.Channel.Legal.path
#print axioms Prophet58.Channel.face_first
#print axioms Prophet58.Channel.face_last
#print axioms Prophet58.Channel.meeting
#print axioms Prophet58.Channel.Bent.mono
#print axioms Prophet58.Channel.segment
#print axioms Prophet58.Channel.Bent.chord
#print axioms Prophet58.Channel.Bent.defect_chord
#print axioms Prophet58.Channel.inflation_pos
#print axioms Prophet58.Channel.dominates
#print axioms Prophet58.Channel.over_square
#print axioms Prophet58.Channel.inverse_square
#print axioms Prophet58.Channel.squeeze
#print axioms Prophet58.Channel.ones_identity
#print axioms Prophet58.Channel.ones_succ
#print axioms Prophet58.Channel.copies_succ
#print axioms Prophet58.Channel.copies_digit
#print axioms Prophet58.Channel.guards_digit
#print axioms Prophet58.Channel.bits_eq
#print axioms Prophet58.Channel.and_digit
#print axioms Prophet58.Channel.cut_digit
#print axioms Prophet58.Channel.power_digit
#print axioms Prophet58.Channel.checked_bit
#print axioms Prophet58.Channel.test_sound
#print axioms Prophet58.Channel.tri_mono
#print axioms Prophet58.Channel.tri_lift
#print axioms Prophet58.Channel.mul_lift
#print axioms Prophet58.Channel.add_lift
#print axioms Prophet58.Channel.sub_lift
#print axioms Prophet58.Channel.Band.D_interp
#print axioms Prophet58.Channel.Band.Q_interp
#print axioms Prophet58.Channel.Band.spatial
#print axioms Prophet58.Channel.long_limit
#print axioms Prophet58.Channel.law_limit
#print axioms Prophet58.Channel.panel_cons
#print axioms Prophet58.Channel.panel_last
#print axioms Prophet58.Channel.Table.assemble
#print axioms Prophet58.Channel.few
#print axioms Prophet58.Channel.many
#print axioms Prophet58.Channel.widen
#print axioms Prophet58.Channel.scale_aux
#print axioms Prophet58.Channel.Rates.bounds
#print axioms Prophet58.Channel.Rates.loss_bound
#print axioms Prophet58.Channel.Rates.rate_bound
#print axioms Prophet58.Channel.Walk.root
#print axioms Prophet58.Channel.Walk.cost
#print axioms Prophet58.Channel.Rates.fees
#print axioms Prophet58.Channel.table_margin
#print axioms Prophet58.Channel.chord_sub
#print axioms Prophet58.Channel.chord_mono
#print axioms Prophet58.Channel.chord_anti
#print axioms Prophet58.Channel.chord_zero
#print axioms Prophet58.Channel.chord_one
#print axioms Prophet58.Channel.quad_diff
#print axioms Prophet58.Channel.quad_rise
#print axioms Prophet58.Channel.Band.drift_core
#print axioms Prophet58.Channel.Band.gradient_ok
#print axioms Prophet58.Channel.Band.compare_grads
#print axioms Prophet58.Channel.Band.cross_grads
#print axioms Prophet58.Channel.Band.raise_mono
#print axioms Prophet58.Channel.common_middle_fails
#print axioms Prophet58.Channel.frac_eq
#print axioms Prophet58.Channel.frac_range
#print axioms Prophet58.Channel.other_frac
#print axioms Prophet58.Channel.Band.control_ok
#print axioms Prophet58.Channel.Band.speed_ok
#print axioms Prophet58.Channel.Band.shifted_ok
#print axioms Prophet58.Channel.Band.excess_ok
#print axioms Prophet58.Channel.Band.core_le
#print axioms Prophet58.Channel.Band.difference
#print axioms Prophet58.Channel.Band.pos_height
#print axioms Prophet58.Channel.Band.linear_height
#print axioms Prophet58.Channel.Band.low_tail
#print axioms Prophet58.Channel.Band.high_tail
#print axioms Prophet58.Channel.Band.outside
#print axioms Prophet58.Channel.rebate
#print axioms Prophet58.Channel.forced_rebate
#print axioms Prophet58.Channel.pair_margin
#print axioms Prophet58.Channel.pair_bound
#print axioms Prophet58.Channel.body_continuous
#print axioms Prophet58.Channel.body_nn
#print axioms Prophet58.Channel.pay_eq
#print axioms Prophet58.Channel.body_eq
#print axioms Prophet58.Channel.power_line
#print axioms Prophet58.Channel.tangent_lower
#print axioms Prophet58.Channel.tangent_exact
#print axioms Prophet58.Channel.body_convex
#print axioms Prophet58.Channel.tariff
#print axioms Prophet58.Channel.pooled_pay
#print axioms Prophet58.Channel.Band.ratio_identity
#print axioms Prophet58.Channel.Band.den_eq
#print axioms Prophet58.Channel.Band.den_pos
#print axioms Prophet58.Channel.Band.quantity_pos
#print axioms Prophet58.Channel.Band.scale_pos
#print axioms Prophet58.Channel.Band.normalized
#print axioms Prophet58.Channel.Band.forms_line
#print axioms Prophet58.Channel.Band.accept_forms
#print axioms Prophet58.Channel.Band.unscale
#print axioms Prophet58.Channel.good
#print axioms Prophet58.Channel.Good.den
#print axioms Prophet58.Channel.Good.scale
#print axioms Prophet58.Channel.mesh_pos
#print axioms Prophet58.Channel.mesh_sq
#print axioms Prophet58.Channel.mesh_le
#print axioms Prophet58.Channel.mesh_small
#print axioms Prophet58.Channel.ratio_eq
#print axioms Prophet58.Channel.shift_limit
#print axioms Prophet58.Channel.allowed_limits
#print axioms Prophet58.Channel.between_shifts
#print axioms Prophet58.Channel.cover_index
#print axioms Prophet58.Channel.micro_nn
#print axioms Prophet58.Channel.size_pos
#print axioms Prophet58.Channel.rates
#print axioms Prophet58.Channel.target_mono
#print axioms Prophet58.Channel.target_nonneg
#print axioms Prophet58.Channel.Follows.trans
#print axioms Prophet58.Channel.Follows.height
#print axioms Prophet58.Channel.Follows.same
#print axioms Prophet58.Channel.Route.stitch
#print axioms Prophet58.Channel.simple_route
#print axioms Prophet58.Channel.Band.aff_rel
#print axioms Prophet58.Channel.Band.aff_line
#print axioms Prophet58.Channel.Band.len_last
#print axioms Prophet58.Channel.Band.offset_min
#print axioms Prophet58.Channel.Band.inner
#print axioms Prophet58.Channel.Band.left
#print axioms Prophet58.Channel.Band.end_line
#print axioms Prophet58.Channel.Band.at_index
#print axioms Prophet58.Channel.Band.col_ok
#print axioms Prophet58.Channel.Band.middle_ok
#print axioms Prophet58.Channel.Band.left_ok
#print axioms Prophet58.Channel.Band.right_ok
#print axioms Prophet58.Channel.Band.convex
#print axioms Prophet58.Channel.branch_take
#print axioms Prophet58.Channel.branch_mix
#print axioms Prophet58.Channel.cap_bound
#print axioms Prophet58.Channel.inside_lower
#print axioms Prophet58.Channel.good_move
#print axioms Prophet58.Channel.delay
#print axioms Prophet58.Channel.Form.digit_zero
#print axioms Prophet58.Channel.Form.row_ok
#print axioms Prophet58.Channel.Form.lit_ok
#print axioms Prophet58.Channel.Form.Realizes.add
#print axioms Prophet58.Channel.Form.Realizes.neg
#print axioms Prophet58.Channel.Form.Realizes.sub
#print axioms Prophet58.Channel.Form.Realizes.scale
#print axioms Prophet58.Channel.Form.Realizes.transform
#print axioms Prophet58.Channel.Form.Realizes.check
#print axioms Prophet58.Channel.Form.Realizes.compare
#print axioms Prophet58.Channel.covers
#print axioms Prophet58.Channel.combine
#print axioms Prophet58.Channel.transfer
#print axioms Prophet58.Channel.large_budget
#print axioms Prophet58.Channel.middle
#print axioms Prophet58.Channel.short_end
#print axioms Prophet58.Channel.small
#print axioms Prophet58.Channel.cubic
#print axioms Prophet58.Channel.Band.Base.bent
#print axioms Prophet58.Channel.Band.Base.lower
#print axioms Prophet58.Channel.Band.Base.speed
#print axioms Prophet58.Channel.Band.time_step
#print axioms Prophet58.Channel.Band.inner_step
#print axioms Prophet58.Channel.translated
#print axioms Prophet58.Channel.express_piece
#print axioms Prophet58.Channel.express_grad
#print axioms Prophet58.Channel.remainder_bound
#print axioms Prophet58.Channel.height_mono
#print axioms Prophet58.Channel.height_aff
#print axioms Prophet58.Channel.height_le
#print axioms Prophet58.Channel.quad_const_le
#print axioms Prophet58.Channel.bezier_H
#print axioms Prophet58.Channel.bezier_Q
#print axioms Prophet58.Channel.dash_H
#print axioms Prophet58.Channel.dash_pos
#print axioms Prophet58.Channel.bezier_bent
#print axioms Prophet58.Channel.Band.Base.order
#print axioms Prophet58.Channel.Band.cellD_pos
#print axioms Prophet58.Channel.Band.drift_ok
#print axioms Prophet58.Channel.Band.need_ok
#print axioms Prophet58.Channel.Band.panel_edge
#print axioms Prophet58.Channel.Band.vertex_bound
#print axioms Prophet58.Channel.center_value
#print axioms Prophet58.Channel.ends
#print axioms Prophet58.Channel.full_route
#print axioms Prophet58.Channel.walk_of_route
#print axioms Prophet58.Channel.Table.walk
#print axioms Prophet58.Channel.P_pos
#print axioms Prophet58.Channel.U_pos
#print axioms Prophet58.Channel.S_pos
#print axioms Prophet58.Channel.T_pos
#print axioms Prophet58.Channel.unit_pos
#print axioms Prophet58.Channel.weight_nn
#print axioms Prophet58.Channel.anchor_nn
#print axioms Prophet58.Channel.side_real
#print axioms Prophet58.Channel.beyond_real
#print axioms Prophet58.Channel.support_power
#print axioms Prophet58.Channel.move
#print axioms Prophet58.Channel.ray
#print axioms Prophet58.Channel.prices_sound

#print axioms Prophet58.Affine.Grid.tail15_ok
#print axioms Prophet58.Affine.Grid.tail15_root
#print axioms Prophet58.Affine.Grid.tail16_ok
#print axioms Prophet58.Affine.Grid.tail16_root
#print axioms Prophet58.Affine.Grid.tail17_ok
#print axioms Prophet58.Affine.Grid.tail17_root
#print axioms Prophet58.Affine.Grid.tail18_ok
#print axioms Prophet58.Affine.Grid.tail18_root
#print axioms Prophet58.Affine.Grid.tail19_ok
#print axioms Prophet58.Affine.Grid.tail19_root
#print axioms Prophet58.Reach.scaled
#print axioms Prophet58.IID.outer_gap
#print axioms Prophet58.IID.outer_seeded
#print axioms Prophet58.IID.two_scaled
#print axioms Prophet58.Reach.mid_pair
#print axioms Prophet58.Reach.pair
#print axioms Prophet58.Reach.few
#print axioms Prophet58.Reach.three_four
#print axioms Prophet58.Reach.budget_value
#print axioms Prophet58.Reach.budget_mono
#print axioms Prophet58.Reach.allowed_right
#print axioms Prophet58.Reach.allowed_rectangle
#print axioms Prophet58.Reach.tangent
#print axioms Prophet58.Reach.label_charge
#print axioms Prophet58.Reach.charged
#print axioms Prophet58.Reach.pool_bound
#print axioms Prophet58.Reach.pair_surplus
#print axioms Prophet58.Reach.pair_scaled
#print axioms Prophet58.Reach.ray_scalar
#print axioms Prophet58.Reach.ray
#print axioms Prophet58.Reach.central
#print axioms Prophet58.Affine.Grid.wide_span
#print axioms Prophet58.Affine.Grid.wide_drop

#print axioms Prophet58.Gate.atom_step
#print axioms Prophet58.Gate.atom_nonneg
#print axioms Prophet58.Gate.atom_deriv
#print axioms Prophet58.Gate.below_deriv
#print axioms Prophet58.Gate.left_deriv
#print axioms Prophet58.Gate.below_anti
#print axioms Prophet58.Gate.below_zero
#print axioms Prophet58.Gate.below_range
#print axioms Prophet58.Gate.left_formula
#print axioms Prophet58.Gate.left_zero
#print axioms Prophet58.Gate.left_pos
#print axioms Prophet58.Gate.left_tangent
#print axioms Prophet58.Gate.value_nonneg
#print axioms Prophet58.Gate.value_ge
#print axioms Prophet58.Gate.tangent
#print axioms Prophet58.Gate.adjacent
#print axioms Prophet58.Gate.increase
#print axioms Prophet58.Gate.move
#print axioms Prophet58.Gate.envelope
#print axioms Prophet58.Gate.at_root
#print axioms Prophet58.Gate.step
#print axioms Prophet58.Gate.cost_bound
#print axioms Prophet58.Gate.poisson_bound
#print axioms Prophet58.Gate.pay_bound
#print axioms Prophet58.Gate.pay_exists
#print axioms Prophet58.Gate.finite_bound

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

#print axioms Prophet58.Polar.power
#print axioms Prophet58.Polar.contact
#print axioms Prophet58.Polar.tangent
#print axioms Prophet58.Polar.combine
#print axioms Prophet58.Polar.slope
#print axioms Prophet58.Polar.tight
#print axioms Prophet58.Polar.opposite
#print axioms Prophet58.Polar.pass
#print axioms Prophet58.Polar.nonneg
#print axioms Prophet58.Polar.more
#print axioms Prophet58.Polar.incoming_mass
#print axioms Prophet58.Polar.shift
#print axioms Prophet58.Polar.Below.zero
#print axioms Prophet58.Polar.Below.last
#print axioms Prophet58.Polar.Below.inherit_left
#print axioms Prophet58.Polar.Below.inherit_right
#print axioms Prophet58.Polar.Grid.denominator
#print axioms Prophet58.Polar.Grid.scale_pos
#print axioms Prophet58.Polar.Grid.tests
#print axioms Prophet58.Polar.Grid.strict32
#print axioms Prophet58.Polar.Grid.strict34
#print axioms Prophet58.Polar.Grid.certificate32
#print axioms Prophet58.Polar.Grid.certificate34
#print axioms Prophet58.Polar.Below.step
#print axioms Prophet58.Polar.Line.minorant
#print axioms Prophet58.Polar.represented
#print axioms Prophet58.Polar.comparison
#print axioms Prophet58.Polar.initial
#print axioms Prophet58.Polar.Grid.sound
#print axioms Prophet58.Polar.Grid.dominating
#print axioms Prophet58.Polar.counter32
#print axioms Prophet58.Polar.counter34
#print axioms Prophet58.Polar.tree
#print axioms Prophet58.Polar.tree_bound
#print axioms Prophet58.Polar.Charge.Net.upper
#print axioms Prophet58.Polar.Charge.Net.expand
#print axioms Prophet58.Polar.Charge.Net.shifted
#print axioms Prophet58.Polar.Charge.Net.le_optimum
#print axioms Prophet58.Polar.Charge.tree_net
#print axioms Prophet58.Polar.Charge.tree_le
#print axioms Prophet58.Polar.Charge.Minor.step
#print axioms Prophet58.Polar.Charge.Bid.minorant
#print axioms Prophet58.Polar.Charge.Net.represented
#print axioms Prophet58.Polar.Charge.Bid.bound
#print axioms Prophet58.Polar.Charge.optimum_le
#print axioms Prophet58.Polar.Charge.dual
#print axioms Prophet58.Polar.Charge.interval
#print axioms Prophet58.Polar.Charge.convex
#print axioms Prophet58.Polar.gain_le
#print axioms Prophet58.Polar.original
#print axioms Prophet58.Polar.seeded
#print axioms Prophet58.Polar.gaussian
#print axioms Prophet58.Polar.failure
#print axioms Prophet58.Polar.root_test
#print axioms Prophet58.Polar.Charge.Param.closed
#print axioms Prophet58.Polar.Charge.Param.compact
#print axioms Prophet58.Polar.Charge.pairs_succ
#print axioms Prophet58.Polar.Charge.compact
#print axioms Prophet58.Polar.Charge.attained
#print axioms Prophet58.Polar.free_iff
#print axioms Prophet58.Polar.attained
#print axioms Prophet58.Polar.Grid.certificate158
#print axioms Prophet58.Polar.lower160
#print axioms Prophet58.Polar.tail158
#print axioms Prophet58.Polar.separator160
#print axioms Prophet58.Polar.raise_cutoff
#print axioms Prophet58.Polar.skip_to
#print axioms Prophet58.Polar.price160
#print axioms Prophet58.Polar.separate160
#print axioms Prophet58.Polar.actual160

#print axioms Prophet58.Margin.tests
#print axioms Prophet58.Margin.areas_ok
#print axioms Prophet58.Margin.wide
#print axioms Prophet58.Margin.capacity
#print axioms Prophet58.Margin.select_area
#print axioms Prophet58.Margin.T_pos
#print axioms Prophet58.Margin.H_pos
#print axioms Prophet58.Margin.Area.scalar
#print axioms Prophet58.Margin.quotient_left
#print axioms Prophet58.Margin.quotient_right
#print axioms Prophet58.Margin.quotient_mono
#print axioms Prophet58.Margin.small_coordinates
#print axioms Prophet58.Margin.half_rate
#print axioms Prophet58.Margin.large_coordinates
#print axioms Prophet58.Margin.coordinates
#print axioms Prophet58.Margin.Area.bounds
#print axioms Prophet58.Margin.row_sound
#print axioms Prophet58.Margin.cover_sound
#print axioms Prophet58.Margin.Box.bounds
#print axioms Prophet58.Margin.Box.corner
#print axioms Prophet58.Margin.strict_balance
#print axioms Prophet58.Margin.compared
#print axioms Prophet58.Margin.excess
#print axioms Prophet58.Margin.certified
#print axioms Prophet58.Margin.alternative
#print axioms Prophet58.Margin.first_k
#print axioms Prophet58.Margin.ratio_positive
#print axioms Prophet58.Margin.correction
#print axioms Prophet58.Margin.necessary
#print axioms Prophet58.Margin.localize
#print axioms Prophet58.Margin.last_iff
#print axioms Prophet58.Margin.short_domain
#print axioms Prophet58.Margin.wide_rejections
#print axioms Prophet58.Margin.restrict_domain
#print axioms Prophet58.Margin.mem_pairs
#print axioms Prophet58.Margin.subtotal_eq
#print axioms Prophet58.Margin.card_eq
#print axioms Prophet58.Margin.total_checked
#print axioms Prophet58.Margin.number_of_pairs
#print axioms Prophet58.Margin.endpoints
#print axioms Prophet58.IID.outside_pairs
#print axioms Prophet58.IID.outer_strict
#print axioms Prophet58.IID.outer_private
#print axioms Prophet58.IID.restrict_weak
#print axioms Prophet58.Margin.extend_start
#print axioms Prophet58.Margin.join
#print axioms Prophet58.Margin.boxes5_ok
#print axioms Prophet58.Margin.boxes16p0_ok
#print axioms Prophet58.Margin.boxes16p1_ok
#print axioms Prophet58.Margin.boxes16p2_ok
#print axioms Prophet58.Margin.boxes16p3_ok
#print axioms Prophet58.Margin.boxes16p4_ok
#print axioms Prophet58.Margin.boxes16p5_ok
#print axioms Prophet58.Margin.boxes16p6_ok
#print axioms Prophet58.Margin.boxes16p7_ok
#print axioms Prophet58.Margin.boxes16_ok
#print axioms Prophet58.Margin.density_cont
#print axioms Prophet58.Margin.density_nn
#print axioms Prophet58.Margin.average_nn
#print axioms Prophet58.Margin.crossing
#print axioms Prophet58.Margin.add_selection
#print axioms Prophet58.Margin.add_rejection
#print axioms Prophet58.Margin.order
#print axioms Prophet58.Margin.clamped_cont
#print axioms Prophet58.Margin.clamped_nn
#print axioms Prophet58.Margin.clamped_mono
#print axioms Prophet58.Margin.clamped_bound
#print axioms Prophet58.Margin.change_weight
#print axioms Prophet58.Margin.aggregate_clamped
#print axioms Prophet58.Margin.polynomial_eq
#print axioms Prophet58.Margin.hinge_cont
#print axioms Prophet58.Margin.segment
#print axioms Prophet58.Margin.left_density
#print axioms Prophet58.Margin.hinge_bill
#print axioms Prophet58.Margin.Curve.H_nn
#print axioms Prophet58.Margin.Curve.H_cont
#print axioms Prophet58.Margin.Curve.H_mono
#print axioms Prophet58.Margin.Curve.H_convex
#print axioms Prophet58.Margin.Curve.H_total
#print axioms Prophet58.Margin.Menu.order
#print axioms Prophet58.Margin.Menu.B_zero
#print axioms Prophet58.Margin.Menu.B_nn
#print axioms Prophet58.Margin.Menu.pays
#print axioms Prophet58.Margin.Menu.locate
#print axioms Prophet58.Margin.Menu.interpolate
#print axioms Prophet58.Margin.Menu.weights
#print axioms Prophet58.Margin.Menu.certified
#print axioms Prophet58.Margin.Menu.permit
#print axioms Prophet58.Margin.Column.sound
#print axioms Prophet58.Margin.Column.base
#print axioms Prophet58.Margin.Column.chord_sound
#print axioms Prophet58.Margin.jump_sound
#print axioms Prophet58.Margin.charge_below
#print axioms Prophet58.Margin.charge_above
#print axioms Prophet58.Margin.reduced
#print axioms Prophet58.Margin.pooled
#print axioms Prophet58.Margin.tail_lower_rejections
#print axioms Prophet58.Margin.positive_rate
#print axioms Prophet58.Margin.cutoff_bound
#print axioms Prophet58.Margin.bill_bound
#print axioms Prophet58.Margin.priced_program
#print axioms Prophet58.Margin.Box.positive
#print axioms Prophet58.Margin.size_corner
#print axioms Prophet58.Margin.Box.loss
#print axioms Prophet58.Margin.cap_rate
#print axioms Prophet58.Margin.Box.rate
#print axioms Prophet58.Margin.Box.sound
#print axioms Prophet58.Margin.Box.gap
#print axioms Prophet58.Margin.Menu.point_ok
#print axioms Prophet58.Margin.Menu.node_ok
#print axioms Prophet58.Margin.Menu.program
#print axioms Prophet58.Margin.Box.grid_sound
#print axioms Prophet58.Margin.Box.grid_gap
#print axioms Prophet58.Margin.interior_rate
#print axioms Prophet58.Margin.Interior.sound
#print axioms Prophet58.Margin.Interior.gap
#print axioms Prophet58.Margin.profile_envelope
#print axioms Prophet58.Margin.Curve.full
#print axioms Prophet58.Margin.profile_sound
#print axioms Prophet58.Margin.witness_failure
#print axioms Prophet58.Margin.explicit_reduction
#print axioms Prophet58.Margin.rejected
#print axioms Prophet58.IID.receipt_reduction
#print axioms Prophet58.IID.receipt_seeded
#print axioms Prophet58.IID.local_error
#print axioms Prophet58.IID.local_tests
#print axioms Prophet58.IID.strict_or_missing
#print axioms Prophet58.IID.seeded_or_missing
#print axioms Prophet58.IID.polynomial_reduction
#print axioms Prophet58.IID.strict_or_rejected
#print axioms Prophet58.IID.seeded_or_rejected
#print axioms Prophet58.IID.strict_or_cost_error
#print axioms Prophet58.IID.seeded_or_cost_error

#print axioms Prophet58.Margin.Offer.debit_bars
#print axioms Prophet58.Margin.Offer.paid
#print axioms Prophet58.Margin.Offer.read_table
#print axioms Prophet58.Margin.Offer.permit
#print axioms Prophet58.Margin.Offer.equiv
#print axioms Prophet58.Margin.Offer.pricing
#print axioms Prophet58.Margin.Offer.last_sample
#print axioms Prophet58.Margin.Offer.cost_ok
#print axioms Prophet58.Margin.Offer.majorant_pays
#print axioms Prophet58.Margin.Offer.price_formula
#print axioms Prophet58.Margin.Offer.charge_sound
#print axioms Prophet58.Margin.Offer.paid_interval
#print axioms Prophet58.Margin.Offer.scaled
#print axioms Prophet58.Affine.Program.pay
#print axioms Prophet58.Affine.Grid.Data.pay
#print axioms Prophet58.Affine.Grid.interval
#print axioms Prophet58.Affine.Grid.append_block
#print axioms Prophet58.Affine.Grid.weight_cap
#print axioms Prophet58.Affine.Grid.floor_scale
#print axioms Prophet58.Affine.Grid.estimate_cost
#print axioms Prophet58.Affine.Grid.free_upper
#print axioms Prophet58.Affine.Grid.block_suffices
#print axioms Prophet58.Affine.Grid.span_suffices
#print axioms Prophet58.Affine.Grid.eligible_actual
#print axioms Prophet58.Affine.Grid.comparison
#print axioms Prophet58.Affine.Grid.table00_block
#print axioms Prophet58.Affine.Grid.table01_block
#print axioms Prophet58.Affine.Grid.table02_block
#print axioms Prophet58.Affine.Grid.table03_block
#print axioms Prophet58.Affine.Grid.table04_block
#print axioms Prophet58.Affine.Grid.table05_block
#print axioms Prophet58.Affine.Grid.table06_block
#print axioms Prophet58.Affine.Grid.table07_block
#print axioms Prophet58.Affine.Grid.table08_block
#print axioms Prophet58.Affine.Grid.table09_block
#print axioms Prophet58.Affine.Grid.table10_block
#print axioms Prophet58.Affine.Grid.table11_block
#print axioms Prophet58.Affine.Grid.table12_block
#print axioms Prophet58.Affine.Grid.table13_block
#print axioms Prophet58.Affine.Grid.table14_block
#print axioms Prophet58.Affine.Grid.table15_block
#print axioms Prophet58.Affine.Grid.table16_block
#print axioms Prophet58.Affine.Grid.table17_block
#print axioms Prophet58.Affine.Grid.table18_block
#print axioms Prophet58.Affine.Grid.table19_block
#print axioms Prophet58.Affine.Grid.table20_block
#print axioms Prophet58.Affine.Grid.table21_block
#print axioms Prophet58.Affine.Grid.table22_block
#print axioms Prophet58.Affine.Grid.table23_block
#print axioms Prophet58.Affine.Grid.table24_block
#print axioms Prophet58.Affine.Grid.table25_block
#print axioms Prophet58.Affine.Grid.table26_block
#print axioms Prophet58.Affine.Grid.table27_block
#print axioms Prophet58.Affine.Grid.table28_block
#print axioms Prophet58.Affine.Grid.table29_block
#print axioms Prophet58.Affine.Grid.table30_block
#print axioms Prophet58.Affine.Grid.table31_block
#print axioms Prophet58.Affine.Grid.table32_block
#print axioms Prophet58.Affine.Grid.table33_block
#print axioms Prophet58.Affine.Grid.table34_block
#print axioms Prophet58.Affine.Grid.table35_block
#print axioms Prophet58.Affine.Grid.table36_block
#print axioms Prophet58.Affine.Grid.table37_block
#print axioms Prophet58.Affine.Grid.table38_block
#print axioms Prophet58.Affine.Grid.table39_block
#print axioms Prophet58.Affine.Grid.table40_block
#print axioms Prophet58.Affine.Grid.table41_block
#print axioms Prophet58.Affine.Grid.table42_block
#print axioms Prophet58.Affine.Grid.table43_block
#print axioms Prophet58.Affine.Grid.table44_block
#print axioms Prophet58.Affine.Grid.table45_block
#print axioms Prophet58.Affine.Grid.table46_block
#print axioms Prophet58.Affine.Grid.table47_block
#print axioms Prophet58.Affine.Grid.table48_block
#print axioms Prophet58.Affine.Grid.table49_block
#print axioms Prophet58.Affine.Grid.table50_block
#print axioms Prophet58.Affine.Grid.table51_block
#print axioms Prophet58.Affine.Grid.table52_block
#print axioms Prophet58.Affine.Grid.table53_block
#print axioms Prophet58.Affine.Grid.table54_block
#print axioms Prophet58.Affine.Grid.table55_block
#print axioms Prophet58.Affine.Grid.table56_block
#print axioms Prophet58.Affine.Grid.table57_block
#print axioms Prophet58.Affine.Grid.table58_block
#print axioms Prophet58.Affine.Grid.table59_block
#print axioms Prophet58.Affine.Grid.table60_block
#print axioms Prophet58.Affine.Grid.table61_block
#print axioms Prophet58.Affine.Grid.table62_block
#print axioms Prophet58.Affine.Grid.table63_block
#print axioms Prophet58.Affine.Grid.table64_block
#print axioms Prophet58.Affine.Grid.table65_block
#print axioms Prophet58.Affine.Grid.table66_block
#print axioms Prophet58.Affine.Grid.table67_block
#print axioms Prophet58.Affine.Grid.table68_block
#print axioms Prophet58.Affine.Grid.table69_block
#print axioms Prophet58.Affine.Grid.table70_block
#print axioms Prophet58.Affine.Grid.table71_block
#print axioms Prophet58.Affine.Grid.table72_block
#print axioms Prophet58.Affine.Grid.table73_block
#print axioms Prophet58.Affine.Grid.table74_block
#print axioms Prophet58.Affine.Grid.table75_block
#print axioms Prophet58.Affine.Grid.table76_block
#print axioms Prophet58.Affine.Grid.table77_block
#print axioms Prophet58.Affine.Grid.table78_block
#print axioms Prophet58.Affine.Grid.band13
#print axioms Prophet58.Affine.Grid.band14
#print axioms Prophet58.Affine.Grid.band15
#print axioms Prophet58.Affine.Grid.band16
#print axioms Prophet58.Affine.Grid.band17
#print axioms Prophet58.Margin.Offer.debit17
#print axioms Prophet58.Boundary.Spos
#print axioms Prophet58.Boundary.Tpos
#print axioms Prophet58.Boundary.Dpos
#print axioms Prophet58.Boundary.ppos
#print axioms Prophet58.Boundary.pmax
#print axioms Prophet58.Boundary.pmono
#print axioms Prophet58.Boundary.tests
#print axioms Prophet58.Boundary.expand
#print axioms Prophet58.Boundary.sound
#print axioms Prophet58.Boundary.pay
#print axioms Prophet58.Boundary.tree4_15
#print axioms Prophet58.Boundary.tree4_16
#print axioms Prophet58.Boundary.tree4_17
#print axioms Prophet58.Boundary.tree5_17
#print axioms Prophet58.Boundary.rejects4_15
#print axioms Prophet58.Boundary.rejects4_16
#print axioms Prophet58.Boundary.rejects4_17
#print axioms Prophet58.Boundary.rejects5_17
#print axioms Prophet58.Boundary.four_obstructions
#print axioms Prophet58.Boundary.rate34
#print axioms Prophet58.Boundary.mass34
#print axioms Prophet58.Boundary.cap34
#print axioms Prophet58.Boundary.rate39
#print axioms Prophet58.Boundary.mass39
#print axioms Prophet58.Boundary.cap39
#print axioms Prophet58.Boundary.tree2_32
#print axioms Prophet58.Boundary.tree2_37
#print axioms Prophet58.Boundary.first_margin
#print axioms Prophet58.Boundary.first_loss
#print axioms Prophet58.Affine.Grid.works
#print axioms Prophet58.Affine.Grid.classify
#print axioms Prophet58.IID.through_seventeen
#print axioms Prophet58.IID.through_seventeen_seeded
#print axioms Prophet58.Geom.chord_next
#print axioms Prophet58.Geom.right_chord
#print axioms Prophet58.Geom.chord_bound
#print axioms Prophet58.Geom.bounded
#print axioms Prophet58.Geom.below
#print axioms Prophet58.Geom.at_zero
#print axioms Prophet58.Geom.put_nonneg
#print axioms Prophet58.Geom.put_bound
#print axioms Prophet58.Geom.put_right
#print axioms Prophet58.Geom.mul_put
#print axioms Prophet58.Geom.recursion
#print axioms Prophet58.Geom.mass_nn
#print axioms Prophet58.Geom.mass_one
#print axioms Prophet58.Geom.mean_zero
#print axioms Prophet58.Geom.geometric_put
#print axioms Prophet58.Geom.one_step
#print axioms Prophet58.Geom.idle
#print axioms Prophet58.Geom.priced
#print axioms Prophet58.Geom.first
#print axioms Prophet58.Geom.call_inc
#print axioms Prophet58.Geom.sum_average
#print axioms Prophet58.Geom.average_inc
#print axioms Prophet58.Geom.blocks
#print axioms Prophet58.Geom.conditional
#print axioms Prophet58.Geom.stop
#print axioms Prophet58.Geom.restart
#print axioms Prophet58.Geom.constant
#print axioms Prophet58.Geom.ceiling
#print axioms Prophet58.Geom.innovation_range
#print axioms Prophet58.Geom.model_nn
#print axioms Prophet58.Geom.model_le
#print axioms Prophet58.Geom.model_eq
#print axioms Prophet58.Geom.secant
#print axioms Prophet58.Geom.local_error
#print axioms Prophet58.Geom.area_deriv
#print axioms Prophet58.Geom.change
#print axioms Prophet58.Geom.area_zero
#print axioms Prophet58.Geom.area_one
#print axioms Prophet58.Geom.slope_angle
#print axioms Prophet58.Geom.squares_nn
#print axioms Prophet58.Geom.squares_succ
#print axioms Prophet58.Geom.subtotal
#print axioms Prophet58.Geom.squares_bound
#print axioms Prophet58.Geom.afford
#print axioms Prophet58.Geom.cover
#print axioms Prophet58.Geom.controlled
#print axioms Prophet58.Geom.fund_root
#print axioms Prophet58.Geom.upper_t
#print axioms Prophet58.Geom.overrun_nn
#print axioms Prophet58.Geom.overrun_le
#print axioms Prophet58.Geom.overrun_limit
#print axioms Prophet58.Geom.bid
#print axioms Prophet58.Geom.lower_t
#print axioms Prophet58.Geom.risk_le
#print axioms Prophet58.Geom.bound
#print axioms Prophet58.Geom.uniform
#print axioms Prophet58.Geom.overrun_formula
#print axioms Prophet58.Geom.finite
#print axioms Prophet58.Geom.gain_le
#print axioms Prophet58.Geom.original
#print axioms Prophet58.Geom.seeded
#print axioms Prophet58.Geom.beta_binomial
#print axioms Prophet58.Geom.tail_strict
#print axioms Prophet58.Geom.separator_iff
#print axioms Prophet58.Geom.unique
#print axioms Prophet58.Geom.comparison
#print axioms Prophet58.Geom.comparison_seeded

#print axioms Prophet58.Dilation.base_pos
#print axioms Prophet58.Dilation.quotient_succ
#print axioms Prophet58.Dilation.odds_factor
#print axioms Prophet58.Dilation.quotient_step
#print axioms Prophet58.Dilation.weighted_moment
#print axioms Prophet58.Dilation.bill
#print axioms Prophet58.Dilation.checks
#print axioms Prophet58.Dilation.old_test_fails
#print axioms Prophet58.Dilation.geometry_good
#print axioms Prophet58.Dilation.spline
#print axioms Prophet58.Dilation.Spline.walk
#print axioms Prophet58.Dilation.leaf
#print axioms Prophet58.Dilation.join
#print axioms Prophet58.Dilation.subtotal_eq
#print axioms Prophet58.Dilation.card_eq
#print axioms Prophet58.Dilation.total
#print axioms Prophet58.Dilation.card_cut
#print axioms Prophet58.Dilation.upper_iff
#print axioms Prophet58.Dilation.mem_cut
#print axioms Prophet58.Dilation.cut_subset
#print axioms Prophet58.Dilation.mem_window
#print axioms Prophet58.Dilation.count
#print axioms Prophet58.Dilation.single_turn
#print axioms Prophet58.Dilation.psi_continuous
#print axioms Prophet58.Dilation.psi_deriv
#print axioms Prophet58.Dilation.psi_nonneg
#print axioms Prophet58.Dilation.advance_pos
#print axioms Prophet58.Dilation.advance_mem
#print axioms Prophet58.Dilation.advance_deriv
#print axioms Prophet58.Dilation.scaled
#print axioms Prophet58.Dilation.log_budget
#print axioms Prophet58.Dilation.valid_scale
#print axioms Prophet58.Dilation.moved_clock
#print axioms Prophet58.Dilation.scaled_step
#print axioms Prophet58.Dilation.Shift.length
#print axioms Prophet58.Dilation.Shift.ratio
#print axioms Prophet58.Dilation.locations
#print axioms Prophet58.Dilation.Shift.step
#print axioms Prophet58.Dilation.Shift.jump_bounds
#print axioms Prophet58.Dilation.derivative_nn
#print axioms Prophet58.Dilation.increment
#print axioms Prophet58.Dilation.monotone
#print axioms Prophet58.Dilation.start_le
#print axioms Prophet58.Dilation.on_path
#print axioms Prophet58.Dilation.terminal
#print axioms Prophet58.Dilation.one_step
#print axioms Prophet58.Dilation.envelope
#print axioms Prophet58.Dilation.raw_cost
#print axioms Prophet58.Dilation.adjusted
#print axioms Prophet58.Dilation.Checks.prices
#print axioms Prophet58.Dilation.Checks.exp
#print axioms Prophet58.Dilation.Checks.room
#print axioms Prophet58.Dilation.Checks.slow
#print axioms Prophet58.Dilation.Checks.price_bound
#print axioms Prophet58.Dilation.Checks.fee
#print axioms Prophet58.Dilation.Checks.final
#print axioms Prophet58.Dilation.LossRates.bounds
#print axioms Prophet58.Dilation.LossRates.loss_bound
#print axioms Prophet58.Dilation.LossRates.rate_bound
#print axioms Prophet58.Dilation.table_gap
#print axioms Prophet58.Dilation.transfer
#print axioms Prophet58.Dilation.edge
#print axioms Prophet58.Dilation.edge_margin
#print axioms Prophet58.Dilation.middle
#print axioms Prophet58.Dilation.gain_iff
#print axioms Prophet58.Dilation.Gain.strict
#print axioms Prophet58.Dilation.from_loss
#print axioms Prophet58.Dilation.along
#print axioms Prophet58.Dilation.long
#print axioms Prophet58.Dilation.outside
#print axioms Prophet58.Dilation.dimensions
#print axioms Prophet58.Dilation.ends
#print axioms Prophet58.Dilation.reduce
#print axioms Prophet58.Dilation.source00
#print axioms Prophet58.Dilation.source01
#print axioms Prophet58.Dilation.source02
#print axioms Prophet58.Dilation.source03
#print axioms Prophet58.Dilation.source04
#print axioms Prophet58.Dilation.source05
#print axioms Prophet58.Dilation.source06
#print axioms Prophet58.Dilation.source07
#print axioms Prophet58.Dilation.source08
#print axioms Prophet58.Dilation.source09
#print axioms Prophet58.Dilation.source10
#print axioms Prophet58.Dilation.source11
#print axioms Prophet58.Dilation.source12
#print axioms Prophet58.Dilation.source13
#print axioms Prophet58.Dilation.source14
#print axioms Prophet58.Dilation.source15
#print axioms Prophet58.Dilation.source16
#print axioms Prophet58.Dilation.source17
#print axioms Prophet58.Dilation.source18
#print axioms Prophet58.Dilation.source19
#print axioms Prophet58.Dilation.source20
#print axioms Prophet58.Dilation.source21
#print axioms Prophet58.Dilation.source22
#print axioms Prophet58.Dilation.source23
#print axioms Prophet58.Dilation.source24
#print axioms Prophet58.Dilation.source25
#print axioms Prophet58.Dilation.scalar00
#print axioms Prophet58.Dilation.scalar01
#print axioms Prophet58.Dilation.scalar02
#print axioms Prophet58.Dilation.scalar03
#print axioms Prophet58.Dilation.scalar04
#print axioms Prophet58.Dilation.scalar05
#print axioms Prophet58.Dilation.scalar06
#print axioms Prophet58.Dilation.scalar07
#print axioms Prophet58.Dilation.scalar08
#print axioms Prophet58.Dilation.scalar09
#print axioms Prophet58.Dilation.scalar10
#print axioms Prophet58.Dilation.scalar11
#print axioms Prophet58.Dilation.scalar12
#print axioms Prophet58.Dilation.scalar13
#print axioms Prophet58.Dilation.scalar14
#print axioms Prophet58.Dilation.scalar15
#print axioms Prophet58.Dilation.scalar16
#print axioms Prophet58.Dilation.scalar17
#print axioms Prophet58.Dilation.scalar18
#print axioms Prophet58.Dilation.scalar19
#print axioms Prophet58.Dilation.scalar20
#print axioms Prophet58.Dilation.scalar21
#print axioms Prophet58.Dilation.scalar22
#print axioms Prophet58.Dilation.scalar23
#print axioms Prophet58.Dilation.scalar24
#print axioms Prophet58.Dilation.scalar25
#print axioms Prophet58.Dilation.scalar26
#print axioms Prophet58.Dilation.scalar27
#print axioms Prophet58.Dilation.scalar28
#print axioms Prophet58.Dilation.scalar29
#print axioms Prophet58.Dilation.scalar30
#print axioms Prophet58.Dilation.scalar31
#print axioms Prophet58.Dilation.scalar32
#print axioms Prophet58.Dilation.scalar33
#print axioms Prophet58.Dilation.scalar34
#print axioms Prophet58.Dilation.scalar35
#print axioms Prophet58.Dilation.scalar36
#print axioms Prophet58.Dilation.scalar37
#print axioms Prophet58.Dilation.scalar38
#print axioms Prophet58.Dilation.scalar39
#print axioms Prophet58.Dilation.scalar40
#print axioms Prophet58.Dilation.scalar41
#print axioms Prophet58.Dilation.scalar42
#print axioms Prophet58.Dilation.scalar43
#print axioms Prophet58.Dilation.scalar44
#print axioms Prophet58.Dilation.scalar45
#print axioms Prophet58.Dilation.scalar46
#print axioms Prophet58.Dilation.scalar47
#print axioms Prophet58.Dilation.scalar48
#print axioms Prophet58.Dilation.scalar49
#print axioms Prophet58.Dilation.scalar50
#print axioms Prophet58.Dilation.scalar51
#print axioms Prophet58.Dilation.scalar52
#print axioms Prophet58.Dilation.scalar53
#print axioms Prophet58.Dilation.scalar54
#print axioms Prophet58.Dilation.scalar55
#print axioms Prophet58.Dilation.scalar56
#print axioms Prophet58.Dilation.scalar57
#print axioms Prophet58.Dilation.scalar58
#print axioms Prophet58.Dilation.scalar59
#print axioms Prophet58.Dilation.scalar60
#print axioms Prophet58.Dilation.scalar61
#print axioms Prophet58.Dilation.scalar62
#print axioms Prophet58.Dilation.scalar63
#print axioms Prophet58.Dilation.scalar64
#print axioms Prophet58.Dilation.scalar65
#print axioms Prophet58.Dilation.scalar66
#print axioms Prophet58.Dilation.scalar67
#print axioms Prophet58.Dilation.scalar68
#print axioms Prophet58.Dilation.scalar69
#print axioms Prophet58.Dilation.scalar70
#print axioms Prophet58.Dilation.scalar71
#print axioms Prophet58.Dilation.scalar72
#print axioms Prophet58.Dilation.scalar73
#print axioms Prophet58.Dilation.scalar74
#print axioms Prophet58.Dilation.scalar75
#print axioms Prophet58.Dilation.scalar76
#print axioms Prophet58.Dilation.scalar77
#print axioms Prophet58.Dilation.scalar78
#print axioms Prophet58.Dilation.certified
#print axioms Prophet58.Dilation.Dates.advance
#print axioms Prophet58.Dilation.step
#print axioms Prophet58.Dilation.remaining
#print axioms Prophet58.Dilation.limits
#print axioms Prophet58.IID.rescaled
#print axioms Prophet58.IID.rescaled_seeded
#print axioms Prophet58.IID.outside_window
#print axioms Prophet58.IID.rescaled_reduction
#print axioms Prophet58.IID.before_limit
#print axioms Prophet58.IID.rescaled_limit

#print axioms Prophet58.Skew.persist
#print axioms Prophet58.Skew.budgets
#print axioms Prophet58.Skew.broad
#print axioms Prophet58.Skew.min_k
#print axioms Prophet58.Skew.positive
#print axioms Prophet58.Skew.correct_step
#print axioms Prophet58.Skew.conclusion
#print axioms Prophet58.Skew.signed_bound
#print axioms Prophet58.Skew.mass_pos
#print axioms Prophet58.Skew.riseA
#print axioms Prophet58.Skew.riseB
#print axioms Prophet58.Skew.variation
#print axioms Prophet58.Skew.span
#print axioms Prophet58.Skew.field_cont
#print axioms Prophet58.Skew.total
#print axioms Prophet58.Skew.integral_nn
#print axioms Prophet58.Skew.integral_min
#print axioms Prophet58.Skew.slack_nn
#print axioms Prophet58.Skew.local_slack
#print axioms Prophet58.Skew.compare
#print axioms Prophet58.Skew.fourth
#print axioms Prophet58.Skew.h3_d
#print axioms Prophet58.Skew.h4_d
#print axioms Prophet58.Skew.bend_x
#print axioms Prophet58.Skew.d3_x
#print axioms Prophet58.Skew.d4_x
#print axioms Prophet58.Skew.slope_r
#print axioms Prophet58.Skew.d3_r
#print axioms Prophet58.Skew.slope_v
#print axioms Prophet58.Skew.d3_v
#print axioms Prophet58.Skew.potential_x
#print axioms Prophet58.Skew.first_x
#print axioms Prophet58.Skew.second_x
#print axioms Prophet58.Skew.third_x
#print axioms Prophet58.Skew.potential_v
#print axioms Prophet58.Skew.second_v
#print axioms Prophet58.Skew.safe.low
#print axioms Prophet58.Skew.safe.pos
#print axioms Prophet58.Skew.safe.scale
#print axioms Prophet58.Skew.safe.ratio
#print axioms Prophet58.Skew.safe.limit
#print axioms Prophet58.Skew.safe.size
#print axioms Prophet58.Skew.safe.weaken
#print axioms Prophet58.Skew.segment
#print axioms Prophet58.Skew.covered.safe_at
#print axioms Prophet58.Skew.clock_segment
#print axioms Prophet58.Skew.covered.advance
#print axioms Prophet58.Skew.area_small
#print axioms Prophet58.Skew.start
#print axioms Prophet58.Skew.taper
#print axioms Prophet58.Skew.inward
#print axioms Prophet58.Skew.upper_line
#print axioms Prophet58.Skew.third_p
#print axioms Prophet58.Skew.upper_p
#print axioms Prophet58.Skew.lower_p
#print axioms Prophet58.Skew.third_m
#print axioms Prophet58.Skew.upper_m
#print axioms Prophet58.Skew.lower_m
#print axioms Prophet58.Skew.reflect
#print axioms Prophet58.Skew.abs_height
#print axioms Prophet58.Skew.abs_h3
#print axioms Prophet58.Skew.third_bound
#print axioms Prophet58.Skew.both
#print axioms Prophet58.Skew.fourth_bound
#print axioms Prophet58.Skew.change_radius
#print axioms Prophet58.Skew.temporal
#print axioms Prophet58.Skew.spatial
#print axioms Prophet58.Skew.density_step
#print axioms Prophet58.Skew.Cube.weight_nonneg
#print axioms Prophet58.Skew.Cube.expand
#print axioms Prophet58.Skew.Cube.monomial
#print axioms Prophet58.Skew.Cube.expansion
#print axioms Prophet58.Skew.Cube.sound
#print axioms Prophet58.Skew.rem_mean
#print axioms Prophet58.Skew.mixed_mean
#print axioms Prophet58.Skew.account_mean
#print axioms Prophet58.Skew.one_step
#print axioms Prophet58.Skew.both_steps
#print axioms Prophet58.Skew.two_side
#print axioms Prophet58.Skew.bound_s
#print axioms Prophet58.Skew.bound_t
#print axioms Prophet58.Skew.bound_j
#print axioms Prophet58.Skew.bound_mix
#print axioms Prophet58.Skew.leading_p
#print axioms Prophet58.Skew.low1_p
#print axioms Prophet58.Skew.low3_p
#print axioms Prophet58.Skew.leading_m
#print axioms Prophet58.Skew.low1_m
#print axioms Prophet58.Skew.low3_m
#print axioms Prophet58.Skew.endpoints
#print axioms Prophet58.Skew.amplitude_bound
#print axioms Prophet58.Skew.envelope
#print axioms Prophet58.Skew.leading_bounds
#print axioms Prophet58.Skew.low_test
#print axioms Prophet58.Skew.low_charge
#print axioms Prophet58.Skew.high_test
#print axioms Prophet58.Skew.high_charge
#print axioms Prophet58.Skew.combined
#print axioms Prophet58.Skew.excess
#print axioms Prophet58.Skew.abs_mult
#print axioms Prophet58.Skew.h2_bound
#print axioms Prophet58.Skew.h3_bound
#print axioms Prophet58.Skew.h4_bound
#print axioms Prophet58.Skew.residue_le
#print axioms Prophet58.Skew.bill_normal
#print axioms Prophet58.Skew.cancellation
#print axioms Prophet58.Skew.conversion
#print axioms Prophet58.Skew.report_eq
#print axioms Prophet58.Skew.standardized
#print axioms Prophet58.Skew.rates
#print axioms Prophet58.Skew.reserve_nn
#print axioms Prophet58.Skew.reserve_change
#print axioms Prophet58.Skew.reserve_mix
#print axioms Prophet58.Skew.reflected
#print axioms Prophet58.Skew.at_three
#print axioms Prophet58.Skew.cushion_d
#print axioms Prophet58.Skew.cushion_bound
#print axioms Prophet58.Skew.obstacle_pos
#print axioms Prophet58.Skew.obstacle
#print axioms Prophet58.Skew.support
#print axioms Prophet58.Skew.recurrence
#print axioms Prophet58.Skew.sixth
#print axioms Prophet58.Skew.raw
#print axioms Prophet58.Skew.mono_moment
#print axioms Prophet58.Skew.price_eq
#print axioms Prophet58.Skew.price_bound
#print axioms Prophet58.Skew.fee_nn
#print axioms Prophet58.Skew.tariff
#print axioms Prophet58.Skew.major
#print axioms Prophet58.Skew.pool_price
#print axioms Prophet58.Skew.pool
#print axioms Prophet58.Skew.majorize
#print axioms Prophet58.Skew.fee_step
#print axioms Prophet58.Skew.adjusted_size
#print axioms Prophet58.Skew.local_comparison
#print axioms Prophet58.Skew.end_bound
#print axioms Prophet58.Skew.branch
#print axioms Prophet58.Skew.walk
#print axioms Prophet58.Skew.scalar
#print axioms Prophet58.Skew.root_cost
#print axioms Prophet58.Skew.enough
#print axioms Prophet58.Skew.loss_bound
#print axioms Prophet58.Skew.cost_bound
#print axioms Prophet58.Skew.margin
#print axioms Prophet58.Skew.explicit
#print axioms Prophet58.Skew.result
#print axioms Prophet58.IID.skew_bound
#print axioms Prophet58.IID.skew_seeded
#print axioms Prophet58.IID.skew_decreasing
#print axioms Prophet58.IID.skew_limit
#print axioms Prophet58.Skew.edge
#print axioms Prophet58.Skew.edge_margin
#print axioms Prophet58.Skew.ceiling_iff
#print axioms Prophet58.Skew.mem_slice
#print axioms Prophet58.Skew.cap_small
#print axioms Prophet58.Skew.limits
#print axioms Prophet58.Skew.ends
#print axioms Prophet58.Skew.natural_iff
#print axioms Prophet58.Skew.broad_gain
#print axioms Prophet58.Skew.strong
#print axioms Prophet58.Skew.all_slots
#print axioms Prophet58.Skew.subtotal_eq
#print axioms Prophet58.Skew.mem_residual
#print axioms Prophet58.Skew.card_slice
#print axioms Prophet58.Skew.card_eq
#print axioms Prophet58.Skew.total_count
#print axioms Prophet58.Skew.card_residual
#print axioms Prophet58.IID.skew_long
#print axioms Prophet58.IID.skew_long_seeded
#print axioms Prophet58.IID.skew_outside
#print axioms Prophet58.IID.skew_reduction

#print axioms Prophet58.Rank.Rule.up_nn
#print axioms Prophet58.Rank.Rule.down_nn
#print axioms Prophet58.Rank.Rule.balance
#print axioms Prophet58.Rank.average
#print axioms Prophet58.Rank.Rule.shifts
#print axioms Prophet58.Rank.normal
#print axioms Prophet58.Rank.step_rule
#print axioms Prophet58.Rank.mass_mult
#print axioms Prophet58.Rank.energy_mult
#print axioms Prophet58.Rank.spike
#print axioms Prophet58.Rank.mass_put
#print axioms Prophet58.Rank.energy_put
#print axioms Prophet58.Rank.segment
#print axioms Prophet58.Rank.mass_pad
#print axioms Prophet58.Rank.root
#print axioms Prophet58.Rank.State.left
#print axioms Prophet58.Rank.State.right
#print axioms Prophet58.Rank.State.finish
#print axioms Prophet58.Rank.State.complete
#print axioms Prophet58.Rank.Word.length
#print axioms Prophet58.Rank.Word.unchanged
#print axioms Prophet58.Rank.Word.deleted
#print axioms Prophet58.Rank.trues
#print axioms Prophet58.Rank.falses
#print axioms Prophet58.Rank.Path.word
#print axioms Prophet58.Rank.avg_const
#print axioms Prophet58.Rank.avg_shift
#print axioms Prophet58.Rank.avg_compare
#print axioms Prophet58.Rank.next_rule
#print axioms Prophet58.Rank.finish_state
#print axioms Prophet58.Rank.normalized
#print axioms Prophet58.Rank.old
#print axioms Prophet58.Rank.total
#print axioms Prophet58.Rank.avg_equal
#print axioms Prophet58.Rank.avg_sum
#print axioms Prophet58.Rank.prior_mean
#print axioms Prophet58.Rank.split_at
#print axioms Prophet58.Rank.State.prior_eq
#print axioms Prophet58.Rank.future_mean
#print axioms Prophet58.Rank.price_layer
#print axioms Prophet58.Rank.score_full
#print axioms Prophet58.Rank.score_forced
#print axioms Prophet58.Rank.erase_zeros
#print axioms Prophet58.Rank.fee_full
#print axioms Prophet58.Rank.fee_forced
#print axioms Prophet58.Rank.cell_take
#print axioms Prophet58.Rank.erase_out
#print axioms Prophet58.Rank.cell_pass
#print axioms Prophet58.Rank.prefix_sum
#print axioms Prophet58.Rank.suffix_sum
#print axioms Prophet58.Rank.fee_take
#print axioms Prophet58.Rank.fee_pass
#print axioms Prophet58.Rank.avg_inc
#print axioms Prophet58.Rank.take_score
#print axioms Prophet58.Rank.old_after
#print axioms Prophet58.Rank.pass_score
#print axioms Prophet58.Rank.price_both
#print axioms Prophet58.Rank.settle
#print axioms Prophet58.Rank.dominate
#print axioms Prophet58.Rank.linear_abs
#print axioms Prophet58.Rank.distance_split
#print axioms Prophet58.Rank.State.tail
#print axioms Prophet58.Rank.base
#print axioms Prophet58.Rank.settle_full
#print axioms Prophet58.Rank.settle_clip
#print axioms Prophet58.Rank.disc_pos
#print axioms Prophet58.Rank.disc_small
#print axioms Prophet58.Rank.Rule.shift_bound
#print axioms Prophet58.Rank.Rule.squares
#print axioms Prophet58.Rank.bank_mono
#print axioms Prophet58.Rank.bank_base
#print axioms Prophet58.Rank.Rule.allowance
#print axioms Prophet58.Rank.end_le
#print axioms Prophet58.Rank.Rule.spatial
#print axioms Prophet58.Rank.Rule.budget
#print axioms Prophet58.Rank.Rule.together
#print axioms Prophet58.Rank.advance
#print axioms Prophet58.Rank.positive_energy
#print axioms Prophet58.Rank.zero_state
#print axioms Prophet58.Rank.pass_estimate
#print axioms Prophet58.Rank.estimate
#print axioms Prophet58.Rank.room
#print axioms Prophet58.Rank.inflation
#print axioms Prophet58.Rank.risk_eq
#print axioms Prophet58.Rank.rough
#print axioms Prophet58.Rank.start
#print axioms Prophet58.Rank.explicit
#print axioms Prophet58.Rank.unit
#print axioms Prophet58.Rank.uniform
#print axioms Prophet58.Rank.last
#print axioms Prophet58.Rank.force
#print axioms Prophet58.Rank.floor_bound
#print axioms Prophet58.Rank.avg_div
#print axioms Prophet58.Rank.probabilities
#print axioms Prophet58.Rank.variation_eq
#print axioms Prophet58.Rank.payoff_eq
#print axioms Prophet58.Rank.price_bound
#print axioms Prophet58.Rank.long_label
#print axioms Prophet58.Rank.labelled
#print axioms Prophet58.Rank.long
#print axioms Prophet58.Rank.legal
#print axioms Prophet58.Rank.short
#print axioms Prophet58.Rank.distance_bounds
#print axioms Prophet58.Rank.coupled
#print axioms Prophet58.Rank.coupling
#print axioms Prophet58.Rank.seeded
#print axioms Prophet58.Rank.improvement

#print axioms Prophet58.Turn.close_real
#print axioms Prophet58.Turn.path_induction
#print axioms Prophet58.Turn.tight_mul
#print axioms Prophet58.Turn.tol_zero
#print axioms Prophet58.Turn.tol_next
#print axioms Prophet58.Turn.tight_pair
#print axioms Prophet58.Turn.upper_pair
#print axioms Prophet58.Turn.payment_upper
#print axioms Prophet58.Turn.lower_pair
#print axioms Prophet58.Turn.payment_lower
#print axioms Prophet58.Turn.minor_cont
#print axioms Prophet58.Turn.minor_end
#print axioms Prophet58.Turn.minor_line
#print axioms Prophet58.Turn.minor_hit
#print axioms Prophet58.Turn.wide
#print axioms Prophet58.Turn.allowance
#print axioms Prophet58.Turn.minor_avg
#print axioms Prophet58.Turn.slot
#print axioms Prophet58.Turn.empty
#print axioms Prophet58.Turn.leaf
#print axioms Prophet58.Turn.step
#print axioms Prophet58.Turn.table
#print axioms Prophet58.Turn.control
#print axioms Prophet58.Turn.calibrated
#print axioms Prophet58.Turn.checked41
#print axioms Prophet58.Turn.checked42
#print axioms Prophet58.Turn.between
#print axioms Prophet58.Turn.persists
#print axioms Prophet58.Turn.small
#print axioms Prophet58.Turn.late_avg
#print axioms Prophet58.Turn.monotone
#print axioms Prophet58.Turn.below
#print axioms Prophet58.Turn.above
#print axioms Prophet58.Turn.obstruction
#print axioms Prophet58.Turn.comparison

#print axioms Prophet58.Height.overflow
#print axioms Prophet58.Height.positive
#print axioms Prophet58.Height.at_most_one
#print axioms Prophet58.Height.share_error
#print axioms Prophet58.Height.ramp_cont
#print axioms Prophet58.Height.ramp_supply
#print axioms Prophet58.Height.Cut.cont
#print axioms Prophet58.Height.Cut.mu_pos
#print axioms Prophet58.Height.Cut.zero
#print axioms Prophet58.Height.Cut.one
#print axioms Prophet58.Height.Cut.mono
#print axioms Prophet58.Height.Cut.concave
#print axioms Prophet58.Height.Cut.step_nn
#print axioms Prophet58.Height.Cut.step_mono
#print axioms Prophet58.Height.Cut.total_step
#print axioms Prophet58.Height.Cut.last_node
#print axioms Prophet58.Height.Cut.sample_total
#print axioms Prophet58.Height.Cut.mean_eq
#print axioms Prophet58.Height.Cut.capped
#print axioms Prophet58.Height.Cut.online_upper
#print axioms Prophet58.Height.Cut.online_root
#print axioms Prophet58.Height.Cut.minor_cont
#print axioms Prophet58.Height.Cut.minor_range
#print axioms Prophet58.Height.Cut.minor_bound
#print axioms Prophet58.Height.Cut.minor_point
#print axioms Prophet58.Height.Cut.witness
#print axioms Prophet58.Height.Cut.product_lower
#print axioms Prophet58.Height.Cut.pointwise
#print axioms Prophet58.Height.Cut.retained
#print axioms Prophet58.Height.finite
#print axioms Prophet58.Height.error_witness
#print axioms Prophet58.Height.sample_within
#print axioms Prophet58.Height.sample_exists
#print axioms Prophet58.Height.score_eq
#print axioms Prophet58.Height.score_seeded
#print axioms Prophet58.Height.score_bounds
#print axioms Prophet58.Height.cap_upper
#print axioms Prophet58.Height.cap_bounds
#print axioms Prophet58.Height.inf_le_one
#print axioms Prophet58.Height.original_pos
#print axioms Prophet58.Height.multiplicative_sample
#print axioms Prophet58.Height.finite_sample
#print axioms Prophet58.Height.retained_inf
#print axioms Prophet58.Height.comparison
#print axioms Prophet58.Height.approximate
#print axioms Prophet58.Height.witness
#print axioms Prophet58.Height.seeded
#print axioms Prophet58.Height.strict_under_cap
#print axioms Prophet58.Height.two
#print axioms Prophet58.Height.long
#print axioms Prophet58.Height.binomial_bound
#print axioms Prophet58.Height.root_lower
#print axioms Prophet58.Height.scale_lower
#print axioms Prophet58.Height.quadratic
#print axioms Prophet58.Height.guarantee
#print axioms Prophet58.Height.small
#print axioms Prophet58.Height.large
#print axioms Prophet58.Height.two_explicit
#print axioms Prophet58.Height.two_randomized
