import PowerSheetTable

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

theorem part2 : segment (compare sheets) 512 64 2 = true := by
  decide +kernel

theorem part3 : segment (compare sheets) 512 64 3 = true := by
  decide +kernel

#print axioms part3
end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
