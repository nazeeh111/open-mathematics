import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_0 : PassRange coverAt 0 6 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_6 : PassRange coverAt 6 10 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_10 : PassRange coverAt 10 13 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom0 : PassRange coverAt 0 13 :=
  (PassRange.join passesCover_0
    (PassRange.join passesCover_6
      passesCover_10))

end UniversalInvolutionGroup.PC.Certificate
