import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_60 : PassRange coverAt 60 66 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_66 : PassRange coverAt 66 72 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom60 : PassRange coverAt 60 72 :=
  (PassRange.join passesCover_60
    passesCover_66)

end UniversalInvolutionGroup.PC.Certificate
