import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_2200 : PassRange checkAt 2200 2400 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_2400 : PassRange checkAt 2400 2600 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom2200 : PassRange checkAt 2200 2600 :=
  (PassRange.join passesEquations_2200
    passesEquations_2400)

end UniversalInvolutionGroup.PC.Certificate
