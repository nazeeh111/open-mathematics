import PowerState14
import PowerState18

/-! Collect pivots 14 through 17, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment14 := (pivots.drop 14).take 4

theorem interval14 :
    (advance state14 segment14 == state18) = true := by
  decide +kernel

#print axioms interval14
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
