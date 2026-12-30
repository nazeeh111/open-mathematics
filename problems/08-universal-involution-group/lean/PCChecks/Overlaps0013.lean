import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_13 : PassRange coverAt 13 16 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_16 : PassRange coverAt 16 19 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom13 : PassRange coverAt 13 19 :=
  (PassRange.join passesCover_13
    passesCover_16)

end UniversalInvolutionGroup.PC.Certificate
