import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_175 : PassRange checkAt 175 200 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_200 : PassRange checkAt 200 225 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom175 : PassRange checkAt 175 225 :=
  (PassRange.join passesEquations_175
    passesEquations_200)

end UniversalInvolutionGroup.PC.Certificate
