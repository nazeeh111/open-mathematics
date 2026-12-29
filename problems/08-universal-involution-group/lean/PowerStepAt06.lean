import PowerState06
import PowerState08

/-! Collect pivots 6 through 7, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment6 := (pivots.drop 6).take 2

theorem interval6 :
    (advance state6 segment6 == state8) = true := by
  decide +kernel

#print axioms interval6
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
