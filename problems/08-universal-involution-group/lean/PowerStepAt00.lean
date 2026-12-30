import PowerState06

/-! Collect pivots 0 through 5, with zero-based indexing. -/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def segment0 := (pivots.drop 0).take 6

theorem interval0 :
    (advance (startState (commList binary)) segment0 == state6) = true := by
  decide +kernel

#print axioms interval0
end UniversalInvolutionGroup.PC.Power.Batch.Pivot
