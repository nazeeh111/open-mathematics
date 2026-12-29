import PowerConclusion
import PowerRange
import PowerSmall

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem squares12 : segment (unaryTest unary unarySquare) baseCount 128 12 = true := by
  decide +kernel

theorem squares13 : segment (unaryTest unary unarySquare) baseCount 128 13 = true := by
  decide +kernel

theorem squares14 : segment (unaryTest unary unarySquare) baseCount 128 14 = true := by
  decide +kernel

#print axioms squares14

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
