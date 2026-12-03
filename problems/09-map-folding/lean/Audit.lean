import SpatialLocality
import SpatialAmalgamation
import PagePeeling
import PagePairSupport
import MiddleSubsequence
import DamagedSpine
import ShortSeamRuns
import RowDisjointness
import GapRuns
import HalfHull
import FoldCorrelation
import BalancedGapNoFold
import SignedGapNoFold
import WeakOrderGrid
import WeakOrderLift
import SignedHinges
import MonotonePackets
import RunKernel
import PhysicalRemotePin
import RemotePin
import ReadoutGrammar
import MatchingRigidity
import ResetSplice
import AsymmetricCapped
import CappedMirror
import CheckGuardLRAT
import PropagationObstruction
import GapMerge
import StreamEquality
import UniversalOrder
import CopyCompression
import AlternatingSeam
import MidpointMatching
import ColumnLogic
import ClauseBank
import RegisterCopy
import LongitudinalCode
import MinimalFactors
import RunGluing
import CutExtrema
import StripCuts
#print axioms MapFolding.exists_rank_iff_validStack
#print axioms MapFolding.stripCounterexample_no_stack
#print axioms MapFolding.propagationObstruction_no_stack
#print axioms MapFolding.propagationObstruction_stable
#print axioms MapFolding.GapMerge.alternates_iff_turn
#print axioms MapFolding.StreamEquality.one_pass_configurations
#print axioms MapFolding.StreamEquality.multi_pass_memory
#print axioms MapFolding.UniversalOrder.below_strict_total_order
#print axioms MapFolding.UniversalOrder.no_same_parity_alternation
#print axioms MapFolding.UniversalOrder.marked_order
#print axioms MapFolding.CopyCompression.compressed_index_le_six
#print axioms MapFolding.CopyCompression.alternates_compressed_iff
#print axioms MapFolding.AlternatingSeam.append_valid
#print axioms MapFolding.AlternatingSeam.restrict_valid
#print axioms MapFolding.StripCuts.no_page_crossings_iff_same_set
#print axioms MapFolding.StripCuts.insertionRank_increasing_iff

#print axioms MapFolding.CutExtrema.computed_arc_consistency
#print axioms MapFolding.CutExtrema.no_extreme_assignment
#print axioms MapFolding.CutExtrema.witness_valid

#print axioms MapFolding.RunGluing.alternates_iff_of_distinct_runs
#print axioms MapFolding.RunGluing.no_alternation_of_separated_blocks
#print axioms MapFolding.RunGluing.left_summary_injective
#print axioms MapFolding.RunGluing.right_summary_injective

#print axioms MapFolding.MinimalFactors.no_north_after_zero
#print axioms MapFolding.MinimalFactors.flipped_reverse_not_prefix
#print axioms MapFolding.MinimalFactors.shortest_bad_prefix
#print axioms MapFolding.MinimalFactors.retained_seed_injective

#print axioms MapFolding.LongitudinalCode.active_mate_unique
#print axioms MapFolding.LongitudinalCode.two_page_mate_unique
#print axioms MapFolding.LongitudinalCode.row_path_unique

#print axioms MapFolding.RegisterCopy.local_four_states
#print axioms MapFolding.RegisterCopy.full_enumeration
#print axioms MapFolding.RegisterCopy.exact_copy_counts
#print axioms MapFolding.RegisterCopy.recorded_stacks_are_valid

#print axioms MapFolding.ColumnLogic.width_four_relation
#print axioms MapFolding.ColumnLogic.gate_readout_iff
#print axioms MapFolding.ColumnLogic.compound_restrictions
#print axioms MapFolding.ColumnLogic.compound_positive
#print axioms MapFolding.ColumnLogic.compound_forbidden_from_projections

#print axioms MapFolding.ClauseBank.typeTwo_certificate
#print axioms MapFolding.ClauseBank.typeOne_certificate
#print axioms MapFolding.ClauseBank.fanout_certificate
#print axioms MapFolding.ClauseBank.fanout_core_states

#print axioms MapFolding.MidpointMatching.matching_iff_coloring

#print axioms MapFolding.CappedMirror.complete_labels
#print axioms MapFolding.CappedMirror.half_projections_valid
#print axioms MapFolding.CappedMirror.half_boundary_exposed
#print axioms MapFolding.CappedMirror.witness_readouts
#print axioms MapFolding.CappedMirror.witnesses_valid
#print axioms MapFolding.CheckGuardLRAT.accepted_unsat

#print axioms MapFolding.AsymmetricCapped.label_fixtures
#print axioms MapFolding.AsymmetricCapped.reset_witnesses
#print axioms MapFolding.AsymmetricCapped.filter_witnesses

#print axioms MapFolding.ResetSplice.splice_directed
#print axioms MapFolding.ResetSplice.splice_noncrossing
#print axioms MapFolding.ResetSplice.terminalSeams_noncrossing
#print axioms MapFolding.ResetSplice.terminalSeam_avoids_incoming
#print axioms MapFolding.ResetSplice.terminalSeam_noncrossing_with_private

#print axioms MapFolding.MatchingRigidity.perfect_page_no_swap
#print axioms MapFolding.MatchingRigidity.perfect_page_one_extension
#print axioms MapFolding.MatchingRigidity.even_page_pair_unique
#print axioms MapFolding.MatchingRigidity.four_exposed_row_blocks

#print axioms MapFolding.ReadoutGrammar.heavy_subtree_of_three_passes
#print axioms MapFolding.ReadoutGrammar.subtree_yield_factor
#print axioms MapFolding.ReadoutGrammar.one_copy_survives
#print axioms MapFolding.ReadoutGrammar.exterior_determines_word
#print axioms MapFolding.ReadoutGrammar.equal_length_substitution_unique

#print axioms MapFolding.RemotePin.regular_run_constant
#print axioms MapFolding.RemotePin.remote_pins_contradict
#print axioms MapFolding.RemotePin.comparable_nesting
#print axioms MapFolding.RemotePin.valley_pages_contradict
#print axioms MapFolding.RemotePin.bracketed_pins_contradict

#print axioms MapFolding.PhysicalRemotePin.no_valid_stack
#print axioms MapFolding.PhysicalRemotePin.no_rank_certificate

#print axioms MapFolding.RunKernel.shortcut_noncrossing
#print axioms MapFolding.RunKernel.dirty_budget
#print axioms MapFolding.RunKernel.clean_interior_exists
#print axioms MapFolding.RunKernel.reaches_kernel

#print axioms MapFolding.MonotonePackets.two_gaps_cannot_both_contain_chain
#print axioms MapFolding.MonotonePackets.distant_separation_rules_out_overlap
#print axioms MapFolding.MonotonePackets.clean_four_window
#print axioms MapFolding.MonotonePackets.clean_two_window

#print axioms MapFolding.SignedHinges.signed_zero_iff_noncrossing
#print axioms MapFolding.SignedHinges.scaled_local_hull
#print axioms MapFolding.SignedHinges.first_rank_same_side_of_last_hinge

#print axioms MapFolding.WeakOrderLift.transport_of_signed
#print axioms MapFolding.WeakOrderLift.tied_checkerboard_coordinate_parities
#print axioms MapFolding.WeakOrderLift.refined_strict_total_order
#print axioms MapFolding.WeakOrderLift.refined_noncrossing
#print axioms MapFolding.WeakOrderGrid.weak_certificate_valid_stack
#print axioms MapFolding.WeakOrderGrid.weak_certificate_has_rank

#print axioms MapFolding.OrderCNF.verify_no_valid_stack
#print axioms MapFolding.SignedGapWitness.labels_roundtrip
#print axioms MapFolding.SignedGapWitness.maekawa
#print axioms MapFolding.SignedGapWitness.lp_feasible
#print axioms MapFolding.SignedGapWitness.upper_strip_valid
#print axioms MapFolding.SignedGapWitness.lower_strip_valid
#print axioms MapFolding.SignedGapWitness.same_middle
#print axioms MapFolding.SignedGapNoFold.no_fold
#print axioms MapFolding.SignedGapNoFold.decision_counterexample

#print axioms MapFolding.BalancedGapWitness.balanced_pair
#print axioms MapFolding.BalancedGapWitness.balanced_every_size
#print axioms MapFolding.BalancedGapNoFold.no_fold
#print axioms MapFolding.FoldCorrelation.marker_equations
#print axioms MapFolding.FoldCorrelation.product_from_face

#print axioms MapFolding.HalfHull.reflection_to_valid_stack
#print axioms MapFolding.HalfHull.support_reflection
#print axioms MapFolding.BalancedGapNoFold.balanced_counterexample
#print axioms MapFolding.HalfHull.finite_hull_iff_midpoint

#print axioms MapFolding.GapRuns.swap_involutive
#print axioms MapFolding.GapRuns.swap_extends
#print axioms MapFolding.GapRuns.distinct_masks

#print axioms MapFolding.RowDisjointness.block_folds

#print axioms MapFolding.ShortSeamRuns.mate_inside
#print axioms MapFolding.ShortSeamRuns.separated_gaps

#print axioms MapFolding.DamagedSpine.convex_target
#print axioms MapFolding.DamagedSpine.contraction_preserves_obstruction

#print axioms MapFolding.MiddleSubsequence.upper
#print axioms MapFolding.MiddleSubsequence.sharp

#print axioms MapFolding.PagePeeling.outermost
#print axioms MapFolding.PageSupport.five_proper_subsets
#print axioms MapFolding.PageSupport.five_impossible
#print axioms MapFolding.PageSupport.binary_support_without_fold
#print axioms MapFolding.PagePairSupport.pair_support_without_fold

#print axioms MapFolding.SpatialAmalgamation.amalgamate
#print axioms MapFolding.SpatialAmalgamation.extend_prefix

#print axioms MapFolding.SpatialLocality.fork_distance
