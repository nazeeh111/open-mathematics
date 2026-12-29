import PCQuery

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem passesCoverFrom204 : PassRange coverAt 204 224 :=
  of_rangeTest (by decide +kernel)

end UniversalInvolutionGroup.PC.Certificate
