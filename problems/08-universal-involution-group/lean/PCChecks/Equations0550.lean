import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_550 : PassRange checkAt 550 600 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_600 : PassRange checkAt 600 650 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom550 : PassRange checkAt 550 650 :=
  (PassRange.join passesEquations_550
    passesEquations_600)

end UniversalInvolutionGroup.PC.Certificate
