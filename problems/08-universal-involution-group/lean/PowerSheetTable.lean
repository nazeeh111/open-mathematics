import PowerLookup

/-! Degree and mask table. Each entry is checked in PowerVerifiedSheets. -/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

def sheets : Table := powerSheets%

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
