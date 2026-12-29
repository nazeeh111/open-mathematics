import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_350 : PassRange checkAt 350 375 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_375 : PassRange checkAt 375 400 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom350 : PassRange checkAt 350 400 :=
  (PassRange.join passesEquations_350
    passesEquations_375)

end UniversalInvolutionGroup.PC.Certificate
