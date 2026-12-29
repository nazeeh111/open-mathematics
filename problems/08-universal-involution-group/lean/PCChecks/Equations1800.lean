import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_1800 : PassRange checkAt 1800 1900 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_1900 : PassRange checkAt 1900 2000 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_2000 : PassRange checkAt 2000 2200 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom1800 : PassRange checkAt 1800 2200 :=
  (PassRange.join passesEquations_1800
    (PassRange.join passesEquations_1900
      passesEquations_2000))

end UniversalInvolutionGroup.PC.Certificate
