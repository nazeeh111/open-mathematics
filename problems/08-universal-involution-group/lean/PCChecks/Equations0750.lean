import PCCheck

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesEquations_750 : PassRange checkAt 750 800 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_800 : PassRange checkAt 800 850 :=
  of_rangeTest (by decide +kernel)

private theorem passesEquations_850 : PassRange checkAt 850 900 :=
  of_rangeTest (by decide +kernel)

theorem passesEquationsFrom750 : PassRange checkAt 750 900 :=
  (PassRange.join passesEquations_750
    (PassRange.join passesEquations_800
      passesEquations_850))

end UniversalInvolutionGroup.PC.Certificate
