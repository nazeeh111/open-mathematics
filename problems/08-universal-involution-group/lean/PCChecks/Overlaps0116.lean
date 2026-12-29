import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_116 : PassRange coverAt 116 128 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_128 : PassRange coverAt 128 140 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom116 : PassRange coverAt 116 140 :=
  (PassRange.join passesCover_116
    passesCover_128)

end UniversalInvolutionGroup.PC.Certificate
