import PowerState10
import PowerState12

/-! Collect pivots 10 through 11, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment10 := (pivots.drop 10).take 2

theorem interval10 :
    (advance state10 segment10 == state12) = true := by
  decide +kernel

#print axioms interval10
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
