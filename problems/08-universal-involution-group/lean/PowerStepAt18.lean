import PowerState18
import PowerState26

/-! Collect pivots 18 through 25, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment18 := (pivots.drop 18).take 8

theorem interval18 :
    (advance state18 segment18 == state26) = true := by
  decide +kernel

#print axioms interval18
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
