import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem passesEquationsFrom100 : PassRange checkAt 100 125 :=
  of_rangeTest (by decide +kernel)

end UniversalInvolutionGroup.PC.Certificate
