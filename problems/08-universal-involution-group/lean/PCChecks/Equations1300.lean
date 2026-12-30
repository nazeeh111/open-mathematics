import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_1300 : PassRange checkAt 1300 1400 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_1400 : PassRange checkAt 1400 1500 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom1300 : PassRange checkAt 1300 1500 :=
  (PassRange.join passesEquations_1300
    passesEquations_1400)

end UniversalInvolutionGroup.PC.Certificate
