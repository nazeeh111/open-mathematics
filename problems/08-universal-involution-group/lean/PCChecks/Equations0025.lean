import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem passesEquationsFrom25 : PassRange checkAt 25 50 :=
  of_rangeTest (by decide +kernel)

end UniversalInvolutionGroup.PC.Certificate
