import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_125 : PassRange checkAt 125 150 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_150 : PassRange checkAt 150 175 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom125 : PassRange checkAt 125 175 :=
  (PassRange.join passesEquations_125
    passesEquations_150)

end UniversalInvolutionGroup.PC.Certificate
