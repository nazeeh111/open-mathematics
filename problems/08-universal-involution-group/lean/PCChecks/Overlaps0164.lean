import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesCover_164 : PassRange coverAt 164 184 :=
  of_rangeTest (by decide +kernel)

private theorem passesCover_184 : PassRange coverAt 184 204 :=
  of_rangeTest (by decide +kernel)

theorem passesCoverFrom164 : PassRange coverAt 164 204 :=
  (PassRange.join passesCover_164
    passesCover_184)

end UniversalInvolutionGroup.PC.Certificate
