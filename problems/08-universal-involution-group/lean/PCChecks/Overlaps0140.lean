import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_140 : PassRange coverAt 140 152 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_152 : PassRange coverAt 152 164 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom140 : PassRange coverAt 140 164 :=
  (PassRange.join passesCover_140
    passesCover_152)

end UniversalInvolutionGroup.PC.Certificate
