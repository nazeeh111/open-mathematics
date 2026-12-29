import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_300 : PassRange checkAt 300 325 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_325 : PassRange checkAt 325 350 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom300 : PassRange checkAt 300 350 :=
  (PassRange.join passesEquations_300
    passesEquations_325)

end UniversalInvolutionGroup.PC.Certificate
