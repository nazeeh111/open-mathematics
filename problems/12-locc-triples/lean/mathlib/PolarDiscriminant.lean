import Mathlib.Tactic.Ring

namespace LOCC.PolarDiscriminant

variable {R : Type*} [CommRing R]

/-- Twenty-seven times the binary quartic discriminant. -/
def numerator (a b c d e : R) : R :=
  4*(12*a*e-3*b*d+c^2)^3 -
    (72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3)^2

/-- One moving double point forces quadratic vanishing. -/
theorem one_node (a b c d e h : R) :
    h^2 ∣ numerator a b c (h*d) (h^2*e) := by
  let v := 12*a*h*e-3*b*d
  let u := 108*a*c*e-27*a*d^2-27*b^2*e
  refine ⟨3*c^2*v^2+4*h*v^3+(4*c^3+6*c*h*v)*u-h^2*u^2, ?_⟩
  unfold numerator v u
  ring

/-- Two distinct moving double points force quartic vanishing. -/
theorem two_nodes (a b c d e h : R) :
    h^4 ∣ numerator (h^2*a) (h*b) c (h*d) (h^2*e) := by
  let v := 12*h^2*a*e-3*b*d
  let u := 108*a*c*e-27*a*d^2-27*b^2*e
  refine ⟨3*c^2*v^2+4*h^2*v^3+(4*c^3+6*c*h^2*v)*u-h^4*u^2, ?_⟩
  unfold numerator v u
  ring

#print axioms one_node
#print axioms two_nodes

end LOCC.PolarDiscriminant
