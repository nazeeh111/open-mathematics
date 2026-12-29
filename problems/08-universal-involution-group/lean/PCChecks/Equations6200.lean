import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_6200 : PassRange checkAt 6200 6400 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_6400 : PassRange checkAt 6400 6600 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_6600 : PassRange checkAt 6600 6800 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom6200 : PassRange checkAt 6200 6800 :=
  (PassRange.join passesEquations_6200
    (PassRange.join passesEquations_6400
      passesEquations_6600))

end UniversalInvolutionGroup.PC.Certificate
