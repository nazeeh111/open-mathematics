import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_31 : PassRange coverAt 31 34 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_34 : PassRange coverAt 34 37 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom31 : PassRange coverAt 31 37 :=
  (PassRange.join passesCover_31
    passesCover_34)

end UniversalInvolutionGroup.PC.Certificate
