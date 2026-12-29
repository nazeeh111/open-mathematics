import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_84 : PassRange coverAt 84 90 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_90 : PassRange coverAt 90 96 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom84 : PassRange coverAt 84 96 :=
  (PassRange.join passesCover_84
    passesCover_90)

end UniversalInvolutionGroup.PC.Certificate
