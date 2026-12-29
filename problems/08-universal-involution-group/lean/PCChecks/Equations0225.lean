import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_225 : PassRange checkAt 225 250 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_250 : PassRange checkAt 250 275 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_275 : PassRange checkAt 275 300 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom225 : PassRange checkAt 225 300 :=
  (PassRange.join passesEquations_225
    (PassRange.join passesEquations_250
      passesEquations_275))

end UniversalInvolutionGroup.PC.Certificate
