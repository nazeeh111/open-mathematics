import PowerConclusion
import PowerRange
import PowerCover

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem cases0 : segment (caseTest unary unarySize) extraCount 1 0 = true := by
  decide +kernel

theorem cases1 : segment (caseTest unary unarySize) extraCount 1 1 = true := by
  decide +kernel

#print axioms cases1

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
