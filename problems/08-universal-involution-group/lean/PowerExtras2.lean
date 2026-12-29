import PowerConclusion
import PowerRange
import PowerCover

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem cases2 : segment (caseTest unary unarySize) extraCount 1 2 = true := by
  decide +kernel

theorem cases3 : segment (caseTest unary unarySize) extraCount 1 3 = true := by
  decide +kernel

#print axioms cases3

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
