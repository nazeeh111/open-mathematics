import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace LOCC.HollowSection

variable {R : Type*} [CommRing R]

/-- Product cancellation for the two oppositely oriented shifts. -/
theorem edges (k a c b d : R) :
    ((k-1)*a+k*c)*((-k-1)*b-k*d) -
    ((-k)*a-(1+k)*c)*(k*b-(1-k)*d) = a*b-c*d := by ring

/-- Eliminating the affine ratios at the fourth-root phase witness. -/
theorem ratio (i t u s : R) (phase : i^2 = -1) (recip : t*u=1)
    (eqn : ((i-1)+i*t)*((-i-1)-i*u)=s) :
    (1-i)*t^2+(3-s)*t+(1+i)=0 := by
  linear_combination t * eqn + (i^2*t+i^2-i) * recip + (t+1)^2 * phase

#print axioms edges
#print axioms ratio

end LOCC.HollowSection
