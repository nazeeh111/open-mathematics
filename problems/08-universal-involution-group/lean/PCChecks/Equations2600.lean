import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_2600 : PassRange checkAt 2600 2800 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_2800 : PassRange checkAt 2800 3000 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom2600 : PassRange checkAt 2600 3000 :=
  (PassRange.join passesEquations_2600
    passesEquations_2800)

end UniversalInvolutionGroup.PC.Certificate
