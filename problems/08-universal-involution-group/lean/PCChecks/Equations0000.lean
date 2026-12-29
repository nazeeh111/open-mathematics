import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem passesEquationsFrom0 : PassRange checkAt 0 25 :=
  of_rangeTest (by decide +kernel)

end UniversalInvolutionGroup.PC.Certificate
