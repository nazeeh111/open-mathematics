import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_19 : PassRange coverAt 19 22 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_22 : PassRange coverAt 22 25 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom19 : PassRange coverAt 19 25 :=
  (PassRange.join passesCover_19
    passesCover_22)

end UniversalInvolutionGroup.PC.Certificate
