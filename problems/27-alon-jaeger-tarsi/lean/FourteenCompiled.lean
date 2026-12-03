import FourteenBase

namespace AJTFourteen

/-- Compiled arithmetic replay for the exact signed residual sums. -/
theorem compiled14 : total = lower14 := by native_decide

#print axioms compiled14
end AJTFourteen
