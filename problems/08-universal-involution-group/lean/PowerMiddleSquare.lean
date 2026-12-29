import PowerMid

/-! Check all 268 coordinates of the square of the proposed commutator. -/

namespace UniversalInvolutionGroup.PC.Power.Batch

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

theorem mid_checked : checkBatch (sqList mid) binarySquare = true := by
  decide +kernel

#print axioms mid_checked
end UniversalInvolutionGroup.PC.Power.Batch
