import PowerConclusion
import PowerRange
import PowerSmall

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem squares8 : segment (unaryTest unary unarySquare) baseCount 128 8 = true := by
  decide +kernel

theorem squares9 : segment (unaryTest unary unarySquare) baseCount 128 9 = true := by
  decide +kernel

theorem squares10 : segment (unaryTest unary unarySquare) baseCount 128 10 = true := by
  decide +kernel

theorem squares11 : segment (unaryTest unary unarySquare) baseCount 128 11 = true := by
  decide +kernel

#print axioms squares11

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
