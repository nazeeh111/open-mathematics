import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_96 : PassRange coverAt 96 104 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_104 : PassRange coverAt 104 116 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom96 : PassRange coverAt 96 116 :=
  (PassRange.join passesCover_96
    passesCover_104)

end UniversalInvolutionGroup.PC.Certificate
