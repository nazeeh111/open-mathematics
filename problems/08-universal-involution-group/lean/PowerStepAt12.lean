import PowerState12
import PowerState14

/-! Collect pivots 12 through 13, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment12 := (pivots.drop 12).take 2

theorem interval12 :
    (advance state12 segment12 == state14) = true := by
  decide +kernel

#print axioms interval12
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
