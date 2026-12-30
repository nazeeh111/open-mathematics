import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_72 : PassRange coverAt 72 78 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_78 : PassRange coverAt 78 84 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom72 : PassRange coverAt 72 84 :=
  (PassRange.join passesCover_72
    passesCover_78)

end UniversalInvolutionGroup.PC.Certificate
