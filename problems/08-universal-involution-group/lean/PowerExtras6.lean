import PowerConclusion
import PowerRange
import PowerCover

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem cases6 : segment (caseTest unary unarySize) extraCount 1 6 = true := by
  decide +kernel

theorem cases7 : segment (caseTest unary unarySize) extraCount 1 7 = true := by
  decide +kernel

#print axioms cases7

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
