import Mathlib.Tactic.Ring

namespace LOCC.SecantTensor

variable {R : Type*} [CommRing R]

/-- A pencil spanned by two rank-one matrices. -/
theorem det_pair (a b c d e f g h x y : R) :
    (x*a*c+y*e*g)*(x*b*d+y*f*h) - (x*a*d+y*e*h)*(x*b*c+y*f*g) =
      x*y*(a*f-b*e)*(c*h-d*g) := by ring

/-- The binary quadratic discriminant of a scaled product of linear forms. -/
theorem product_discriminant (a b c d k : R) :
    (k*(a*d+b*c))^2 - 4*(k*a*c)*(k*b*d) = (k*(a*d-b*c))^2 := by ring

#print axioms det_pair
#print axioms product_discriminant

end LOCC.SecantTensor
