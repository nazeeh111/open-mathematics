import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_650 : PassRange checkAt 650 700 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_700 : PassRange checkAt 700 750 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom650 : PassRange checkAt 650 750 :=
  (PassRange.join passesEquations_650
    passesEquations_700)

end UniversalInvolutionGroup.PC.Certificate
