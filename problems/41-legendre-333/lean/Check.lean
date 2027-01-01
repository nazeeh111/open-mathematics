import Edits
import Kernel
import Counts
import Disagreements
import BinaryRanks
import Inheritance
import Jacobi
import Common
import EraseAffine
import ColumnAlign
import Skew
import SkewTransfer
import EvenTransfer
import Sharp
import Plane
import Supports
import MarginBudget
import Five
import OrbitTests
import NormBridge
import CubicValues
import LagProbes
import ColumnProducts
import TripVariation
import CrossSigns
import AxisSigns
import Span
import Four
import Short
import PhaseRates
import PhaseFive
import PhaseBound
import PhaseResidue
import CycleSum
import Distance
import Rotating
import TripleMoments
import RotateLags
import LayerParity
import Nearby
import Harmonic
import SkewSpectrum
import EightMarginCheck
import ThirdPairs
import Opposite
import LocalPower
import Chord
import Completion
import Step37
import MomentCoupling
import OrbitCost

/-! A downstream client. Re-instantiate the theorem without the
abbreviation for the length-111 relaxation. -/
open Legendre

example {a b : ZMod 333 → ℤ} (h : IsPair a b) {c d e : ZMod 3}
    (ha : Trip.Phase.Rates a c (c+d) (c-d))
    (hx : Trip.Phase.Rate (Trip.part b 0) e)
    (hy : Trip.Phase.Rate (Trip.part b 1) (e+d)) :
    Trip.Phase.Rate (Trip.part b (-1)) (e-d) :=
  Trip.Phase.five h ha hx hy

example {a b : ZMod 333 → ℤ} (h : IsPair a b) {i j k u v w : ZMod 3}
    (ha : Trip.Phase.Rates a i j k) (hb : Trip.Phase.Rates b u v w) :
    Trip.Phase.Affine a ∧ Trip.Phase.Affine b ∧ (i+j+k=0 ∨ u+v+w=0) :=
  Trip.Phase.affine_rates h ha hb

example (a b : ZMod 333 → ℤ) (h : IsPair a b) (i : ZMod 111) (hi : i ≠ 0) :
    corr (project p111 a) i + corr (project p111 b) i = -6 := by
  simpa [hi] using exact111 h i

example (a b : ZMod 333 → ℤ) (h : IsPair a b) :
    ∃ w ∈ ({a+b, a-b} : Set (ZMod 333 → ℤ)), ∀ k : ZMod 3,
      ∃ i : ZMod 333, ZMod.castHom (by decide : 3 ∣ 333) (ZMod 3) i = k ∧
        w i ≠ w (i+111) := by
  rcases Trip.sign_triples h with t|t
  · exact ⟨a+b, Or.inl rfl, t⟩
  · exact ⟨a-b, Or.inr rfl, t⟩

example (a b c d : ZMod 333 → ℤ) (h : IsPair a b) (g : IsPair c d)
    (s : ∀ k, corr a k=corr c k)
    (t : ∀ k, ∑ i, a (i+k)*b i=∑ i, c (i+k)*d i) :
    ∃ j, (∀ i, c i=a (i-j)) ∧ ∀ i, d i=b (i-j) :=
  Cross.one_auto_333 h g s t

-- Deliberately use the two affine predicates in the exact group conclusion.
example (a b : ZMod 333 → ℤ) (h : IsPair a b) :
    ∃ H ∈ ([[1], [1,73], [1,10,100], [1,121,322], [1,211,232]] :
       List (List (ZMod 333))),
    ∀ u, (IsUnit u ∧ Multiplier a u ∧ Multiplier b u) ↔ u ∈ H :=
  common_multiplier_groups h

-- State the shift count in terms of the generated binary space for
-- either orientation, with no hypothesis on one row's symmetries.
example (a b : ZMod 333 → ℤ) (h : IsPair a b) (r : Bool) :
    ∃ good : Finset (ZMod 333), 321 ≤ good.card ∧ ∀ s ∈ good,
      Nat.card (Binary.space (Binary.aligned a b r s)) = 2^332 :=
  (Binary.rank_bounds h r).2

example (a b : ZMod 333 → ℤ) (h : IsPair a b)
    {u v : ZMod 333} (hu : thirdGraph u) (hv : thirdGraph v) (ne : u ≠ v)
    (uu : IsUnit u) (uv : IsUnit v) (ha : Multiplier a u) (hb : Multiplier b v)
    (s : ZMod 333) (hs : p3 s ≠ 0) :
    corr (project p111 a) (p111 s) = 3*corr a s :=
  ((distinct_lag_test h hu hv ne uu uv ha hb).2 s hs).1

example (a b c d : ZMod 333 → ℤ) (h : IsPair a b) (g : IsPair c d)
    (ea : Erase.erased a = Erase.erased c) (eb : Erase.erased b = Erase.erased d)
    {l : ZMod 111}
    (pa : Columns.Period (project p111 a) (project p111 c) l)
    (pb : Columns.Period (project p111 b) (project p111 d) l) :
    l = 0 ∧ ∀ i, c (i+37)-a (i+37) = c i-a i ∧ d (i+37)-b (i+37) = d i-b i :=
  Columns.aligned_columns h g ea eb pa pb

#print axioms Legendre.project_corr
#print axioms Legendre.necessary111
#print axioms Legendre.centered
#print axioms Legendre.pair_iff_counts
#print axioms Legendre.no112
#print axioms Legendre.noCommon16
#print axioms Legendre.noCommon127
#print axioms Legendre.Jacobi.weights
#print axioms Legendre.Jacobi.maskTest
#print axioms Legendre.Jacobi.period_three
#print axioms Legendre.center_equiv
#print axioms Legendre.commonModThree
#print axioms Legendre.Fourth.impossible
#print axioms Legendre.Six.noCommonSix
#print axioms Legendre.cover
#print axioms Legendre.common_multiplier_groups
#print axioms Legendre.Binary.mask_eq
#print axioms Legendre.Binary.combination
#print axioms Legendre.Binary.aperiodic
#print axioms Legendre.Binary.inverse
#print axioms Legendre.Binary.span
#print axioms Legendre.Binary.rank_bounds
#print axioms Legendre.Binary.reflection_inherits

#print axioms Legendre.Erase.noFourthStep
#print axioms Legendre.Erase.noFourth
#print axioms Legendre.Erase.noFourthAffine
#print axioms Legendre.distinct_lag_test
#print axioms Legendre.Columns.aligned_columns
#print axioms Legendre.Skew.noPair
#print axioms Legendre.Skew.noReversing
#print axioms Legendre.SkewTransfer.transfer
#print axioms Legendre.EvenTransfer.inherit_corr
#print axioms Legendre.EvenTransfer.transfer
#print axioms Legendre.Sharp.witness
#print axioms Legendre.Sharp.cubic_lags
#print axioms Legendre.Plane.count
#print axioms Legendre.Plane.invariance
#print axioms Legendre.Plane.divisible
#print axioms Legendre.Plane.smaller_box
#print axioms Legendre.Supports.product
#print axioms Legendre.MarginBudget.divisible
#print axioms Legendre.MarginBudget.budget
#print axioms Legendre.Five.one_five
#print axioms Legendre.Five.progression
#print axioms Legendre.Remaining.criterion
#print axioms Legendre.Remaining.count
#print axioms Legendre.Remaining.reduced
#print axioms Legendre.Remaining.sizes
#print axioms Legendre.NormBridge.norm_nine
#print axioms Legendre.NormBridge.norm_three
#print axioms Legendre.NormBridge.norm_clean
#print axioms Legendre.NormBridge.relative_product
#print axioms Legendre.NormBridge.value_norm
#print axioms Legendre.NormBridge.upper_close
#print axioms Legendre.NormBridge.lower_norm
#print axioms Legendre.NormBridge.sub_atZ
#print axioms Legendre.NormBridge.cubic_substitution
#print axioms Legendre.NormBridge.norm_substitution
#print axioms Legendre.NormBridge.product_value
#print axioms Legendre.NormBridge.full_product
#print axioms Legendre.Lag.fourth_lower
#print axioms Legendre.Lag.support
#print axioms Legendre.Lag.probe_values
#print axioms Legendre.Lag.exact_zero
#print axioms Legendre.Lag.criterion
#print axioms Legendre.Col.norm_product
#print axioms Legendre.Col.det_corr
#print axioms Legendre.Col.cube_frob
#print axioms Legendre.Col.residues_flat
#print axioms Legendre.Col.no_edge
#print axioms Legendre.Col.constant_diff
#print axioms Legendre.Col.collision
#print axioms Legendre.Col.opposite_zero
#print axioms Legendre.Col.pair_collision
#print axioms Legendre.Trip.coeff_flat
#print axioms Legendre.Trip.row_energy
#print axioms Legendre.Trip.large_gap
#print axioms Legendre.Trip.offdiag
#print axioms Legendre.Trip.power_obstruction
#print axioms Legendre.Trip.no_channels
#print axioms Legendre.Trip.pack_blocks
#print axioms Legendre.Trip.full_budget
#print axioms Legendre.Trip.full_edge
#print axioms Legendre.Trip.distinct_frozen
#print axioms Legendre.Trip.no_two
#print axioms Legendre.Trip.sign_triples
#print axioms Legendre.Cross.modFrob
#print axioms Legendre.Cross.frob_step
#print axioms Legendre.Cross.square_quotient
#print axioms Legendre.Cross.phase
#print axioms Legendre.Cross.unit_position
#print axioms Legendre.Cross.monomial
#print axioms Legendre.Cross.transfer_laws
#print axioms Legendre.Cross.indicator_gram
#print axioms Legendre.Cross.pos_norm
#print axioms Legendre.Cross.ordered_uniqueness
#print axioms Legendre.Cross.ordered_333
#print axioms Legendre.Cross.one_auto_333
#print axioms Legendre.Axis.pair_off_zero
#print axioms Legendre.Axis.corr_parity
#print axioms Legendre.Axis.corr_switch
#print axioms Legendre.Axis.half_relation
#print axioms Legendre.Axis.pair_at_zero
#print axioms Legendre.Axis.center
#print axioms Legendre.Axis.boundary
#print axioms Legendre.Axis.row_relation
#print axioms Legendre.Axis.axes_both
#print axioms Legendre.Trip.Span.one_dist
#print axioms Legendre.Trip.Span.row_sum
#print axioms Legendre.Trip.Span.distances
#print axioms Legendre.Trip.Span.degree
#print axioms Legendre.Trip.Span.crossing_arithmetic
#print axioms Legendre.Trip.Span.stop
#print axioms Legendre.Trip.Four.mass
#print axioms Legendre.Trip.Four.reverse
#print axioms Legendre.Trip.Four.support_sym
#print axioms Legendre.Trip.Four.four_dvd
#print axioms Legendre.Trip.Four.parity
#print axioms Legendre.Trip.Four.last_table
#print axioms Legendre.Trip.Four.first_tables
#print axioms Legendre.Short.exchange
#print axioms Legendre.Short.form
#print axioms Legendre.Short.bound
#print axioms Legendre.Short.identity
#print axioms Legendre.Short.parity
#print axioms Legendre.Short.obstruction
#print axioms Legendre.Short.half_rule
#print axioms Legendre.Trip.Phase.flat_factor
#print axioms Legendre.Trip.Phase.alternative
#print axioms Legendre.Trip.Phase.affine_rates
#print axioms Legendre.Trip.Phase.swapped
#print axioms Legendre.Trip.Phase.forced_cycle
#print axioms Legendre.Trip.Phase.from_flat
#print axioms Legendre.Trip.Phase.five
#print axioms Legendre.Trip.Phase.dominant
#print axioms Legendre.Trip.Phase.sizes
#print axioms Legendre.Trip.Phase.few_orbits
#print axioms Legendre.Trip.Phase.field_constraints
#print axioms Legendre.Edits.radius_parity
#print axioms Legendre.Edits.difference
#print axioms Legendre.Edits.insertion
#print axioms Legendre.Edits.reward_le
#print axioms Legendre.Edits.exact_score
#print axioms Legendre.Edits.weighted_bound
#print axioms Legendre.Edits.eighteen
#print axioms Legendre.CycleSum.constant_on_triples
#print axioms Legendre.CycleSum.constant_on_cycles
#print axioms Legendre.CycleSum.regular_iff
#print axioms Legendre.CycleSum.physical
#print axioms Legendre.CycleSum.cycle_formula
#print axioms Legendre.CycleSum.necessary
#print axioms Legendre.Distance.differences
#print axioms Legendre.Distance.agreements
#print axioms Legendre.Distance.score
#print axioms Legendre.Distance.contraction
#print axioms Legendre.Distance.interval
#print axioms Legendre.Distance.estimate
#print axioms Legendre.Distance.nine
#print axioms Legendre.Distance.exclusion
#print axioms Legendre.Distance.eight
#print axioms Legendre.Distance.two_sites
#print axioms Legendre.Distance.recovery
#print axioms Legendre.Rotating.totals
#print axioms Legendre.Rotating.complement
#print axioms Legendre.Rotating.projected
#print axioms Legendre.Rotating.lag37
#print axioms Legendre.Rotating.imageCheck
#print axioms Legendre.Rotating.checked
#print axioms Legendre.Rotating.affine
#print axioms Legendre.Rotating.projected_map
#print axioms Legendre.Rotating.lag_sum
#print axioms Legendre.Rotating.invariant
#print axioms Legendre.Rotating.lag_map
#print axioms Legendre.Rotating.no_offset
#print axioms Legendre.Rotating.lift
#print axioms Legendre.Rotating.literal
#print axioms Legendre.TripleMoments.local_formula
#print axioms Legendre.TripleMoments.at_zero
#print axioms Legendre.TripleMoments.fiber
#print axioms Legendre.TripleMoments.local_score
#print axioms Legendre.TripleMoments.actual_sum
#print axioms Legendre.TripleMoments.levels
#print axioms Legendre.TripleMoments.tests
#print axioms Legendre.Rotating.agrees
#print axioms Legendre.Rotating.three_probes
#print axioms Legendre.Rotating.residual
#print axioms Legendre.Rotating.final_check
#print axioms Legendre.Rotating.even_score
#print axioms Legendre.Rotating.mod_three
#print axioms Legendre.LayerParity.squares
#print axioms Legendre.LayerParity.square_bit
#print axioms Legendre.LayerParity.zero
#print axioms Legendre.LayerParity.reflect
#print axioms Legendre.LayerParity.paired
#print axioms Legendre.LayerParity.four
#print axioms Legendre.LayerParity.obstruction
#print axioms Legendre.Nearby.sign
#print axioms Legendre.Nearby.local_bound
#print axioms Legendre.Nearby.estimate
#print axioms Legendre.Nearby.discrete
#print axioms Legendre.Nearby.parity
#print axioms Legendre.Nearby.band
#print axioms Legendre.Nearby.balanced
#print axioms Legendre.Nearby.other_shifts
#print axioms Legendre.Harmonic.triple_div
#print axioms Legendre.Harmonic.column
#print axioms Legendre.Harmonic.inversion
#print axioms Legendre.Harmonic.cycle
#print axioms Legendre.Harmonic.three
#print axioms Legendre.SkewSpectrum.band
#print axioms Legendre.SkewSpectrum.repeats
#print axioms Legendre.SkewSpectrum.times_three
#print axioms Legendre.SkewSpectrum.totals
#print axioms Legendre.SkewSpectrum.joint
#print axioms Legendre.SkewSpectrum.recover
#print axioms Legendre.SkewSpectrum.column_change
#print axioms Legendre.SkewSpectrum.determined
#print axioms Legendre.EightMargins.identity
#print axioms Legendre.EightMargins.residues
#print axioms Legendre.EightMargins.separate_of_test
#print axioms Legendre.EightMargins.certified
#print axioms Legendre.EightMargins.separate
#print axioms Legendre.LiftCounts.triple_identity
#print axioms Legendre.LiftCounts.site
#print axioms Legendre.LiftCounts.formula
#print axioms Legendre.LiftCounts.at_lag
#print axioms Legendre.LiftCounts.central
#print axioms Legendre.LiftCounts.criterion
#print axioms Legendre.OrbitCost.one
#print axioms Legendre.OrbitCost.cycle
#print axioms Legendre.OrbitCost.opposite
#print axioms Legendre.OrbitCost.shifted
#print axioms Legendre.OrbitCost.increment
#print axioms Legendre.OrbitCost.unique_rotation
#print axioms Legendre.OrbitCost.central
#print axioms Legendre.ThirdPairs.first
#print axioms Legendre.ThirdPairs.second
#print axioms Legendre.ThirdPairs.project_ok
#print axioms Legendre.ThirdPairs.projected
#print axioms Legendre.ThirdPairs.structure_table
#print axioms Legendre.ThirdPairs.remaining
#print axioms Legendre.Opposite.total
#print axioms Legendre.Opposite.mass_parts
#print axioms Legendre.Opposite.symmetry
#print axioms Legendre.Opposite.split
#print axioms Legendre.Opposite.shift
#print axioms Legendre.Opposite.mixed_corr
#print axioms Legendre.Opposite.mixed_sum
#print axioms Legendre.Opposite.mixed_mass
#print axioms Legendre.Opposite.parity
#print axioms Legendre.Opposite.projected
#print axioms Legendre.Opposite.bound
#print axioms Legendre.LocalPower.reconstruct
#print axioms Legendre.LocalPower.half_corr
#print axioms Legendre.LocalPower.transform
#print axioms Legendre.LocalPower.balance
#print axioms Legendre.LocalPower.flip
#print axioms Legendre.LocalPower.vanishing
#print axioms Legendre.LocalPower.obstruction
#print axioms Legendre.Chord.triple
#print axioms Legendre.Chord.orbit_cost
#print axioms Legendre.Chord.transport
#print axioms Legendre.Chord.inherited
#print axioms Legendre.Chord.determinant
#print axioms Legendre.Chord.spectral
#print axioms Legendre.Chord.sparse
#print axioms Legendre.Chord.singular
#print axioms Legendre.Chord.unique
#print axioms Legendre.Chord.mass
#print axioms Legendre.Chord.parallel
#print axioms Legendre.Chord.antiparallel
#print axioms Legendre.Completion.compare
#print axioms Legendre.Completion.equal_change
#print axioms Legendre.Completion.scale
#print axioms Legendre.Completion.mass
#print axioms Legendre.Completion.lift
#print axioms Legendre.Completion.uniform
#print axioms Legendre.Step.difference
#print axioms Legendre.Step.along
#print axioms Legendre.Step.same_column
#print axioms Legendre.Step.zero
#print axioms Legendre.Step.signs
#print axioms Legendre.Step.criterion
#print axioms Legendre.Moment.dispersion
#print axioms Legendre.Moment.pure
#print axioms Legendre.Moment.mixed
#print axioms Legendre.Moment.block_criterion
#print axioms Legendre.Moment.gram
#print axioms Legendre.Moment.null_cross
#print axioms Legendre.Moment.separated
