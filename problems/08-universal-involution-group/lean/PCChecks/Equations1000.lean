import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem passesEquationsFrom1000 : PassRange checkAt 1000 1100 :=
  of_rangeTest (by decide +kernel)

end UniversalInvolutionGroup.PC.Certificate
