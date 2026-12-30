import PowerState36

/-! Collect pivots 36 through 59, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment36 := pivots.drop 36

theorem interval36 :
    (finish state36 segment36 == trim (normal mid letters)) = true := by
  decide +kernel

#print axioms interval36
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
