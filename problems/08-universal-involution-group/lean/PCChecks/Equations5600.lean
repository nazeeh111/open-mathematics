import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_5600 : PassRange checkAt 5600 5800 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_5800 : PassRange checkAt 5800 6000 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_6000 : PassRange checkAt 6000 6200 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom5600 : PassRange checkAt 5600 6200 :=
  (PassRange.join passesEquations_5600
    (PassRange.join passesEquations_5800
      passesEquations_6000))

end UniversalInvolutionGroup.PC.Certificate
