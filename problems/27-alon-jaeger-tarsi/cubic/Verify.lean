import Inputs
import Transform

namespace AJT.Cubic
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem doubleBound : lower datadouble = 973809070011859320 := by decide +kernel
theorem twoBound : lower datatwo = 1197191327032673180 := by decide +kernel
theorem one6Bound : lower dataone6 = 6576029841923414941040 := by decide +kernel
theorem two6Bound : lower datatwo6 = 1692740821144793699920 := by decide +kernel
theorem three6Bound : lower datathree6 = 720235363909057231540 := by decide +kernel

theorem witnesses :
    (7 : Int)*4*5^5*10^13 < lower datadouble ∧
    (9 : Int)*4*5^5*10^13 < lower datatwo ∧
    (1052 : Int)*4*5^6*10^14 < lower dataone6 ∧
    (270 : Int)*4*5^6*10^14 < lower datatwo6 ∧
    (115 : Int)*4*5^6*10^14 < lower datathree6 := by
  rw [doubleBound, twoBound, one6Bound, two6Bound, three6Bound]
  decide +kernel

#print axioms doubleBound
#print axioms twoBound
#print axioms one6Bound
#print axioms two6Bound
#print axioms three6Bound
#print axioms witnesses
end AJT.Cubic
