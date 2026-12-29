import PowerConclusion
import PowerRange
import PowerPairValues

/-!
Check each coordinate of the two-variable identity. Subdividing the
calculation into ranges limits peak memory during kernel reduction.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option exponentiation.threshold 512

def coordinateCheck (j : Nat) :=
  if h : j < 268 then pairTest binary binarySquare ⟨j,h⟩ else false

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
