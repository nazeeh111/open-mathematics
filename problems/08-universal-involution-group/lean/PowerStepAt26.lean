import PowerState26
import PowerState36

/-! Collect pivots 26 through 35, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment26 := (pivots.drop 26).take 10

theorem interval26 :
    (advance state26 segment26 == state36) = true := by
  decide +kernel

#print axioms interval26
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
