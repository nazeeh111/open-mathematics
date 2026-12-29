import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_7400 : PassRange checkAt 7400 7600 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_7600 : PassRange checkAt 7600 7754 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom7400 : PassRange checkAt 7400 7754 :=
  (PassRange.join passesEquations_7400
    passesEquations_7600)

end UniversalInvolutionGroup.PC.Certificate
