import HermitianCoordinates
import Clifford
import FlagExample
import BlockDilation
import FeedbackCenter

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
