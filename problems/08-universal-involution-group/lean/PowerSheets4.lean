import PowerSheetTable

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

theorem part4 : segment (compare sheets) 512 64 4 = true := by
  decide +kernel

theorem part5 : segment (compare sheets) 512 64 5 = true := by
  decide +kernel

#print axioms part5
end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
