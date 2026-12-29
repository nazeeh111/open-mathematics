import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_3000 : PassRange checkAt 3000 3200 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_3200 : PassRange checkAt 3200 3400 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom3000 : PassRange checkAt 3000 3400 :=
  (PassRange.join passesEquations_3000
    passesEquations_3200)

end UniversalInvolutionGroup.PC.Certificate
