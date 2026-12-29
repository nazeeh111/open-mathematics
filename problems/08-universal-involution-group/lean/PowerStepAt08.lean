import PowerState08
import PowerState10

/-! Collect pivots 8 through 9, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment8 := (pivots.drop 8).take 2

theorem interval8 :
    (advance state8 segment8 == state10) = true := by
  decide +kernel

#print axioms interval8
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
