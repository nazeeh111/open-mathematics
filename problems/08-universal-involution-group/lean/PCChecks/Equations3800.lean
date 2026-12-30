import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_3800 : PassRange checkAt 3800 4000 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_4000 : PassRange checkAt 4000 4200 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_4200 : PassRange checkAt 4200 4400 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom3800 : PassRange checkAt 3800 4400 :=
  (PassRange.join passesEquations_3800
    (PassRange.join passesEquations_4000
      passesEquations_4200))

end UniversalInvolutionGroup.PC.Certificate
