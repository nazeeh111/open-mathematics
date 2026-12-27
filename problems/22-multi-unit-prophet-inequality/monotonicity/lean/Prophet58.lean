import Prophet58.Bernstein
import Prophet58.Calibrated
import Prophet58.Coverage
import Prophet58.Dual
import Prophet58.Finite
import Prophet58.Fixed
import Prophet58.Grid
import Prophet58.Limit
import Prophet58.Triangle
import Prophet58.Tail
import Prophet58.Statement
import Prophet58.MeshComplete
import Prophet58.PairComplete
import Prophet58.ThreeUpper
import Prophet58.TrioComplete
import Prophet58.BulkComplete
import Prophet58.MatchFixed
import Prophet58.EnvelopeComplete
import Prophet58.VirtualComplete
import Prophet58.DifferencePeak
import Prophet58.ScoreComplete
import Prophet58.CrossComplete
import Prophet58.CoinComplete
import Prophet58.RegretComplete
import Prophet58.ChannelComplete
import Prophet58.ReachComplete
import Prophet58.GateComplete
import Prophet58.TiltComplete
import Prophet58.PolarCalibrated
import Prophet58.MarginComplete
import Prophet58.BoundaryComplete
import Prophet58.BoundaryUnique
import Prophet58.DilationLimit
import Prophet58.SkewFinal
import Prophet58.RankComplete
import Prophet58.TurnComplete
import Prophet58.HeightExplicit
import Prophet58.MomentComplete
import Prophet58.AffineComplete
import Prophet58.HeatComplete
import Prophet58.QuartComplete

/-!
Formal components of the adjacent comparison.

* 'IID.original' identifies the recurrence-based value with the
  product-law model, including the expected top-k subset sum.
* 'IID.adapted_iff' equates the recursive policy class with Borel
  acceptance events depending only on the observed prefix.
  'IID.seeded_optimal' permits arbitrary independent private seeds.
* 'first_step' and 'one_rejection' are unconditional comparisons of infima.
* 'IID.early' proves the stronger first three drops at every capacity.
  'IID.adjacent_early' gives their common statement with the general
  bound. Neither needs a numerical table or an unproved estimate.
* 'IID.one_choice' and 'IID.one_limit' prove stronger estimates for
  one slot at all horizons. 'IID.one_decreasing' uses a distinct,
  table-free proof of the strict comparison.
* 'IID.two_choice' and 'IID.two_limit' are unconditional at every
  two-choice horizon. They use fully checked interval data and two
  piecewise linear functions with kernel-checked inequalities.
* 'IID.three_choice' and 'IID.three_limit' use a bilinear comparison
  and two-sided intervals for three selections. The independent seed
  and direct adapted-decision formulations give the same gap.
* 'IID.bulk_explicit', 'IID.bulk_gap' and 'IID.bulk_limit' give
  quantitative bounds for k*(T+1-k) ≥ 10^8*(T+1). The first proof
  uses an analytic Gaussian estimate. 'IID.bulk_rational' supplies
  an alternative proof using 400 kernel-checked coefficients.
* 'Match.ratio_classification' characterizes all horizon pairs
  that compare every pair of laws with matching prophet counts.
  'Match.fixed' gives a single law for each capacity whose ratios
  strictly increase at every step above capacity.
* 'IID.affine_gap' and 'IID.affine_seeded' verify the first twelve
  steps for all capacities. 'IID.affine_finite' sums those bounds.
* 'IID.heat_bound' and 'IID.heat_seeded' verify the adjacent
  comparison for D ≥ 50. 'IID.heat_limit' gives the tail correction.
* 'IID.four_choice' and 'IID.four_seeded' cover every horizon
  at capacity four. 'IID.four_limit' sums the lower bound.
* 'CurveTransfer.actual' proves a simultaneous reversal for individual
  laws subject to an affine bound and a common prophet expectation.
  'CurveTransfer.no_map' rules out a transfer with these properties.
* 'IID.virtual_loss' bounds the finite loss by a virtual excess on
  binary trees with beta convex-order constraints. 'IID.virtual_change'
  compares the infima at two horizons via those excesses.
* 'IID.normalized_extrema' bounds the scaled differences at
  two choices on both sides of strict local extrema.
* 'IID.score_upper' bounds the drop from above for every
  selection budget and horizon. 'IID.score_seeded' allows
  arbitrary independent private randomness.
* 'IID.crossing' gives the forward and backward interpolation
  identities with calibrated visits, Jensen inequalities and the
  weighted energy bound. 'IID.crossing_seeded' allows a private seed.
* 'IID.coin_bound' gives an adjacent decrease for a large selection
  budget via a finite real-rooted polynomial comparison.
  'IID.coin_seeded' allows any independent private seed.
* 'IID.difference_minimum' gives the sharp comparison of bounded
  rewards as the least possible excess of a virtual policy.
  'IID.difference_seeded' treats the independent seed model.
* 'IID.long_bound' proves the uniform strict comparison at every
  longer horizon of at least 130000. 'IID.finite_reduction' gives
  the exact equivalence with the stated finite subproblem.
* 'IID.outer_gap' and 'IID.outer_seeded' give the uniform lower
  coefficient 1/400 on the stated union of ranges. 'IID.two_scaled'
  includes every horizon with two selections.
* 'Gate.finite_bound' treats the cutoff relaxation with both budgets.
  'Gate.poisson_bound' applies to the calibrated comparison trees.
* 'Tilt.original' and 'Tilt.seeded' apply a continuous splitting profile to
  the original value. 'Tilt.false_test' refutes a second moment criterion.
* 'Polar.root_test' applies a charged affine comparison to the original
  infima. 'Polar.failure' tests a bound on an auxiliary control problem.
  'Polar.actual160' proves failure of the cutoff test at the true separator.
* 'IID.restrict_weak' reduces the weak comparison to 373891935 pairs.
  'IID.polynomial_reduction' and 'IID.strict_or_rejected' specify the cost
  and local certificate consequences of a failure at either threshold.
* 'IID.through_seventeen' gives the quantitative bound for at most
  seventeen rejections. 'Affine.Grid.classify' identifies all exceptions
  to the uncharged test in the stated range. 'Geom.comparison' is a
  signed comparison at the unique binomial separator.
* 'IID.rescaled' proves a strict decrease from 58616 draws, and earlier
  in specified capacity bands. 'IID.rescaled_reduction' gives the exact
  finite set left by this argument. 'IID.rescaled_limit' bounds the tail.
* 'IID.skew_bound' gives a signed Gaussian bound for the adjacent gap.
  'IID.skew_long' covers every capacity from 24245 draws.
  'IID.skew_reduction' gives an equivalent finite comparison.
* 'Rank.coupling' proves a simultaneous comparison on deletion ranks.
  'Rank.improvement' gives strict gain when the scale is at least 25.
* 'Turn.comparison' gives strict decrease and rules out coupling the
  two calibrated terminal probabilities by deleting one rejection.
* 'Height.comparison' quantifies the effect of imposing a cap.
* 'Height.two_explicit' produces a finite two-choice witness.
* 'IID.moment_loss' and 'IID.moment_seeded' give a strict loss
  bound when both budgets are at least four. 'IID.dual_every_law'
  proves the shared correction with the same tree for all laws.
* 'Ternary.fixed_law_increase' shows why a fixed law is insufficient.
* 'Three.enclosure' and 'Three.second_step' give a 26-place interval and
  the next unconditional comparison at capacity two.
* 'Threshold.calibrated' supplies the labelled policy at the exact
  infimum, including an upper approximation by ordinary finite laws.
* 'simultaneous_transfer' proves the law comparison, the entropy bound
  and the resulting inequality between infima on the same tree.
* 'priced_transfer' turns the local numerical inequalities and a cost
  envelope into the quantitative adjacent estimate. The paper and
  integer programs verify the required local estimates.
* 'Ledger.tables' checks all scalar output rows and their parameter cover.
* 'limit_corollary' proves the consequence of summing adjacent estimates.

The accompanying README distinguishes the verified statements from
the mathematical arguments and integer programs outside the kernel.
-/
