import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_53 : PassRange coverAt 53 57 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_57 : PassRange coverAt 57 60 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom53 : PassRange coverAt 53 60 :=
  (PassRange.join passesCover_53
    passesCover_57)

end UniversalInvolutionGroup.PC.Certificate
