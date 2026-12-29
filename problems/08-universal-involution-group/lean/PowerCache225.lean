import PowerSheetTable

/-! First high-weight test with a table shared between equations. -/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

def eq225 : List Line := powerLines% 225

theorem table225 : test sheets ⟨225,by decide⟩ eq225 = true := by
  decide +kernel

#print axioms table225

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
