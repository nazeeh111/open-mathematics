import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_3400 : PassRange checkAt 3400 3600 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_3600 : PassRange checkAt 3600 3800 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom3400 : PassRange checkAt 3400 3800 :=
  (PassRange.join passesEquations_3400
    passesEquations_3600)

end UniversalInvolutionGroup.PC.Certificate
