import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_1500 : PassRange checkAt 1500 1600 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_1600 : PassRange checkAt 1600 1700 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_1700 : PassRange checkAt 1700 1800 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom1500 : PassRange checkAt 1500 1800 :=
  (PassRange.join passesEquations_1500
    (PassRange.join passesEquations_1600
      passesEquations_1700))

end UniversalInvolutionGroup.PC.Certificate
