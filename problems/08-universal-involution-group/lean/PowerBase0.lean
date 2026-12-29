import PowerConclusion
import PowerRange
import PowerSmall

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem squares0 : segment (unaryTest unary unarySquare) baseCount 128 0 = true := by
  decide +kernel

theorem squares1 : segment (unaryTest unary unarySquare) baseCount 128 1 = true := by
  decide +kernel

theorem squares2 : segment (unaryTest unary unarySquare) baseCount 128 2 = true := by
  decide +kernel

theorem squares3 : segment (unaryTest unary unarySquare) baseCount 128 3 = true := by
  decide +kernel

theorem squares4 : segment (unaryTest unary unarySquare) baseCount 128 4 = true := by
  decide +kernel

theorem squares5 : segment (unaryTest unary unarySquare) baseCount 128 5 = true := by
  decide +kernel

theorem squares6 : segment (unaryTest unary unarySquare) baseCount 128 6 = true := by
  decide +kernel

theorem squares7 : segment (unaryTest unary unarySquare) baseCount 128 7 = true := by
  decide +kernel

#print axioms squares7

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
