import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_45 : PassRange coverAt 45 49 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_49 : PassRange coverAt 49 53 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom45 : PassRange coverAt 45 53 :=
  (PassRange.join passesCover_45
    passesCover_49)

end UniversalInvolutionGroup.PC.Certificate
