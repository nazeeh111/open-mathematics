import PowerSheetTable

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

theorem part6 : segment (compare sheets) 512 64 6 = true := by
  decide +kernel

theorem part7 : segment (compare sheets) 512 64 7 = true := by
  decide +kernel

#print axioms part7
end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
