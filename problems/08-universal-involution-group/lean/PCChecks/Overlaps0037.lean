import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_37 : PassRange coverAt 37 41 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_41 : PassRange coverAt 41 45 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom37 : PassRange coverAt 37 45 :=
  (PassRange.join passesCover_37
    passesCover_41)

end UniversalInvolutionGroup.PC.Certificate
