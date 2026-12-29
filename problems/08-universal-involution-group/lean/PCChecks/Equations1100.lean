import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_1100 : PassRange checkAt 1100 1200 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_1200 : PassRange checkAt 1200 1300 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom1100 : PassRange checkAt 1100 1300 :=
  (PassRange.join passesEquations_1100
    passesEquations_1200)

end UniversalInvolutionGroup.PC.Certificate
