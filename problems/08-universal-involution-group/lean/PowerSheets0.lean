import PowerSheetTable

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

theorem part0 : segment (compare sheets) 512 64 0 = true := by
  decide +kernel

theorem part1 : segment (compare sheets) 512 64 1 = true := by
  decide +kernel

#print axioms part1
end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
