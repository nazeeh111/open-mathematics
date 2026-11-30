import HermitianCoordinates
import Clifford
import FlagExample
import BlockDilation
import FeedbackCenter
import CommonLine
import HollowExtension
import ProjectiveBranches
import QubitContinuation
import DetectorWeights
import SpinDetector
import MatchingExtension
import SpinGram
import BellTagWeights

#print axioms LOCC.encode_decode
#print axioms LOCC.decode_encode
#print axioms LOCC.seven_constraint_threshold
#print axioms LOCC.three_constraint_threshold
#print axioms LOCC.Clifford.hermitian
#print axioms LOCC.Clifford.square
#print axioms LOCC.Clifford.anticommute
#print axioms LOCC.Clifford.trace_generator
#print axioms LOCC.Clifford.trace_products
#print axioms LOCC.Clifford.imaginary_product_hermitian

#print axioms LOCC.FlagExample.weight_normalization
#print axioms LOCC.FlagExample.gram_times_v
#print axioms LOCC.FlagExample.frame_coefficients
#print axioms LOCC.FlagExample.frame_reconstruction
#print axioms LOCC.FlagExample.perturbation_gap


#print axioms LOCC.BlockDilation.dilation_hermitian
#print axioms LOCC.BlockDilation.commute_iff_cross_hermitian

namespace BlockDilationAcceptance

open LOCC.BlockDilation

local instance : Zero (Blocks Int) := ⟨⟨0, 0, 0, 0⟩⟩
local instance : Mul (Blocks Int) := ⟨multiply⟩
local instance : Add (Blocks Int) :=
  ⟨fun a b => ⟨a.upperLeft + b.upperLeft, a.upperRight + b.upperRight,
    a.lowerLeft + b.lowerLeft, a.lowerRight + b.lowerRight⟩⟩

private def transpose := blockAdjoint (id : Int → Int)
private def diagonal : Blocks Int := ⟨1, 0, 0, 2⟩
private def secondDiagonal : Blocks Int := ⟨3, 0, 0, 4⟩
private def shift : Blocks Int := ⟨0, 1, 0, 0⟩

example : blockAdjoint transpose (dilation transpose shift) =
    dilation transpose shift := by rfl

example : multiply (dilation transpose diagonal) (dilation transpose secondDiagonal) =
    multiply (dilation transpose secondDiagonal) (dilation transpose diagonal) := by rfl

example : multiply (dilation transpose diagonal) (dilation transpose shift) ≠
    multiply (dilation transpose shift) (dilation transpose diagonal) := by
  intro h
  have entry := congrArg (fun a : Blocks (Blocks Int) => a.upperLeft.upperRight) h
  change (0 : Int) = 2 at entry
  omega

end BlockDilationAcceptance

#print axioms LOCC.FeedbackCenter.encoding_unitary_scaled
#print axioms LOCC.FeedbackCenter.effect_hermitian
#print axioms LOCC.FeedbackCenter.complement_hermitian
#print axioms LOCC.FeedbackCenter.tag_involution
#print axioms LOCC.FeedbackCenter.tag_commutes
#print axioms LOCC.FeedbackCenter.tag_conjugates_effect
#print axioms LOCC.FeedbackCenter.effect_orthogonality_traces
#print axioms LOCC.FeedbackCenter.complement_orthogonality_traces
#print axioms LOCC.FeedbackCenter.schur_positive_minors

#print axioms LOCC.CommonLine.singleton_column
#print axioms LOCC.CommonLine.overlap_ne_one_of_inner_zero
#print axioms LOCC.CommonLine.endpoint_difference

#print axioms LOCC.HollowExtension.cross_product_of_equal_cofactors
#print axioms LOCC.HollowExtension.phaseBlock_symmetric
#print axioms LOCC.HollowExtension.symmetric_of_equal_cofactors_pivot12
#print axioms LOCC.HollowExtension.symmetric_of_equal_cofactors_pivot13
#print axioms LOCC.HollowExtension.quaternion_product_sign
#print axioms LOCC.HollowExtension.quaternion_compressions
#print axioms LOCC.HollowExtension.phase_fixes_own_cross_form
#print axioms LOCC.HollowExtension.phased_third_cross_form

#print axioms LOCC.ProjectiveBranches.sign_reversed_of_complement
#print axioms LOCC.ProjectiveBranches.anticommutes_of_complement
#print axioms LOCC.ProjectiveBranches.complement_of_anticommutes
#print axioms LOCC.ProjectiveBranches.sign_squares_to_one
#print axioms LOCC.ProjectiveBranches.pauli_swaps_halves
#print axioms LOCC.ProjectiveBranches.pauli_anticommutes_with_sign
#print axioms LOCC.ProjectiveBranches.sign_commutes_with_itself_at_00

#print axioms LOCC.QubitContinuation.spectral_projections_of_preserved_effect
#print axioms LOCC.QubitContinuation.preserved_effect_of_spectral_projections

#print axioms LOCC.DetectorWeights.weighted_sum_le_threshold
#print axioms LOCC.DetectorWeights.budget_bound
#print axioms LOCC.DetectorWeights.fractional_prefix_bound

open LOCC.DetectorWeights in
example : weightedSum [(5, 7), (2, 4), (0, 2)] = 5 * 7 + 2 * 4 := by decide

#print axioms LOCC.SpinDetector.scaled_square_identity
#print axioms LOCC.SpinDetector.positive_of_minors
#print axioms LOCC.SpinDetector.fixture_positive_minors
#print axioms LOCC.SpinDetector.fixture_positive_forms

#print axioms LOCC.MatchingExtension.opposite_pairs_do_not_cancel
#print axioms LOCC.MatchingExtension.occupied_cell_amplitudes_zero
#print axioms LOCC.MatchingExtension.rational_matching_signs
#print axioms LOCC.MatchingExtension.graph_numerator_entries
#print axioms LOCC.MatchingExtension.graph_margin_minors
#print axioms LOCC.MatchingExtension.graph_margin_positive

#print axioms LOCC.MatchingExtension.gaussian_parallelogram
#print axioms LOCC.MatchingExtension.difference_norm_eq
#print axioms LOCC.MatchingExtension.twice_cross_mass_le_squared_mass
#print axioms LOCC.MatchingExtension.normalized_cross_mass_le_two

#print axioms LOCC.SpinGram.cubic_of_zero_pair_minors
#print axioms LOCC.SpinGram.cubic_negative_of_positive_diagonal
#print axioms LOCC.SpinGram.imaginary_gram_cycle_real

#print axioms LOCC.BellTagWeights.vanished_weights_of_two_components
#print axioms LOCC.BellTagWeights.axis_of_nonzero_weights
#print axioms LOCC.BellTagWeights.hodge_preserves_coordinate_plane_iff
#print axioms LOCC.BellTagWeights.hodge_square
