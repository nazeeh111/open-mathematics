import PowerEarly
import PowerCompletion

/-!
The grid still records every square coordinate. The relations consult
only coordinates of weight at most eight. The output in the last two
layers is specified by the exact ordered word.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def unaryAnswer : Nat → Nat := unaryResult%
def proposal := unaryCols unaryAnswer
def unarySquare := complete (sqList unary) proposal

theorem unary_checked :
    (shortOrder (sqList unary) == trim (normal proposal letters)) = true := by
  rw [Early.correct]
  decide +kernel

theorem on_square {A : Type} (C : Coordinates table A) (k : Nat) (i : Index) :
    sqBit C i (input (Grid.bit unary k)) = Grid.bit unarySquare k i :=
  short_square C _ _ unary_checked k i

#print axioms on_square
end UniversalInvolutionGroup.PC.Power.Batch
