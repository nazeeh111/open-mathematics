import PowerConclusion
import PowerRange
import PowerCover

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem cases4 : segment (caseTest unary unarySize) extraCount 1 4 = true := by
  decide +kernel

theorem cases5 : segment (caseTest unary unarySize) extraCount 1 5 = true := by
  decide +kernel

#print axioms cases5

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
