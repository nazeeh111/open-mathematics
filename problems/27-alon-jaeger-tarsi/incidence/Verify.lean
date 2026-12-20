import Inputs
import Transform

namespace AJT.Incidence

set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem f0 : lower dataf0 = 41178547929305620 := by decide +kernel
theorem f1 : lower dataf1 = 1825649085911620 := by decide +kernel
theorem f2 : lower dataf2 = 28961804928113680 := by decide +kernel
theorem f3 : lower dataf3 = 28546978201697680 := by decide +kernel
theorem eight : lower dataeight = 1451279980503962731592 := by decide +kernel
theorem seven : lower dataseven = 5381024976157452436632 := by decide +kernel

theorem witnesses :
    (32 : Int)*4*5^5*10^11 < lower dataf0 ∧
    (1 : Int)*4*5^5*10^11 < lower dataf1 ∧
    (23 : Int)*4*5^5*10^11 < lower dataf2 ∧
    (22 : Int)*4*5^5*10^11 < lower dataf3 ∧
    (92 : Int)*4*5^8*10^13 < lower dataeight ∧
    (344 : Int)*4*5^8*10^13 < lower dataseven := by
  rw [f0,f1,f2,f3,eight,seven]
  decide +kernel

#print axioms f0
#print axioms f1
#print axioms f2
#print axioms f3
#print axioms eight
#print axioms seven
#print axioms witnesses
end AJT.Incidence
