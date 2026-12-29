import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_6800 : PassRange checkAt 6800 7000 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_7000 : PassRange checkAt 7000 7200 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_7200 : PassRange checkAt 7200 7400 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom6800 : PassRange checkAt 6800 7400 :=
  (PassRange.join passesEquations_6800
    (PassRange.join passesEquations_7000
      passesEquations_7200))

end UniversalInvolutionGroup.PC.Certificate
