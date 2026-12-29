import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_900 : PassRange checkAt 900 950 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_950 : PassRange checkAt 950 1000 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom900 : PassRange checkAt 900 1000 :=
  (PassRange.join passesEquations_900
    passesEquations_950)

end UniversalInvolutionGroup.PC.Certificate
