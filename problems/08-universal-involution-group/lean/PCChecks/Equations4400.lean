import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_4400 : PassRange checkAt 4400 4600 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_4600 : PassRange checkAt 4600 4800 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_4800 : PassRange checkAt 4800 5000 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom4400 : PassRange checkAt 4400 5000 :=
  (PassRange.join passesEquations_4400
    (PassRange.join passesEquations_4600
      passesEquations_4800))

end UniversalInvolutionGroup.PC.Certificate
