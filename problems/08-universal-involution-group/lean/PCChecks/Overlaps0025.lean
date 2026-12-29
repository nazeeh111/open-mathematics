import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_25 : PassRange coverAt 25 28 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_28 : PassRange coverAt 28 31 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom25 : PassRange coverAt 25 31 :=
  (PassRange.join passesCover_25
    passesCover_28)

end UniversalInvolutionGroup.PC.Certificate
