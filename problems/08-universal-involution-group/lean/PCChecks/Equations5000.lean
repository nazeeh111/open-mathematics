import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_5000 : PassRange checkAt 5000 5200 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_5200 : PassRange checkAt 5200 5400 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_5400 : PassRange checkAt 5400 5600 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom5000 : PassRange checkAt 5000 5600 :=
  (PassRange.join passesEquations_5000
    (PassRange.join passesEquations_5200
      passesEquations_5400))

end UniversalInvolutionGroup.PC.Certificate
