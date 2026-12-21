import Mathlib.Tactic.LinearCombination

/-!
Algebra of the differential constraints. The coefficient ring can
itself be a polynomial ring. Its only characteristic hypothesis is
5 = 0. The ten edges are in lexicographic order on five vertices.
-/

namespace AJT.Cubic
variable {R : Type} [CommRing R]

/-- Edge 12 is forced to zero. Relabel to obtain any chosen edge. -/
theorem edge (h5 : (5 : R) = 0) (a b c d e f g h i j : R)
    (t123 : a + b + e = 0) (t124 : a + c + f = 0)
    (t125 : a + d + g = 0) (t134 : b + c + h = 0)
    (t135 : b + d + i = 0) (t145 : c + d + j = 0)
    (t234 : e + f + h = 0) (t235 : e + g + i = 0)
    (t245 : f + g + j = 0) (t345 : h + i + j = 0) : a = 0 := by
  linear_combination
    2*t123 + 2*t124 + 2*t125 - t134 - t135 - t145 - t234 - t235 - t245 + 2*t345 - a*h5

/-- Square derivatives along y,z,y-z arise from the three edges. -/
theorem triangle (h5 : (5 : R) = 0) (p q r : R)
    (h : p + 4*q + r = 0) : p + r + (p - 2*q + r) = 0 := by
  linear_combination 2*h - 2*q*h5

theorem polar (h5 : (5 : R) = 0) (p q r : R)
    (a : p = 0) (b : r = 0) (c : p - 2*q + r = 0) : q = 0 := by
  linear_combination 3*a + 3*b - 3*c - q*h5

/-- Coefficients at (3,1,1), (4,1) and (3,2) in the
directional equations. The unit coefficient can be prescribed
at any noncoloop, possibly using a different direction each time. -/
theorem factor3 (h5 : (5 : R) = 0) (a : R) (h : 4*a = 0) : a = 0 := by
  linear_combination a*h5 - h

theorem factor2 (h5 : (5 : R) = 0) (a : R) (h : 2*a = 0) : a = 0 := by
  linear_combination 3*h - a*h5

theorem mixed (h5 : (5 : R) = 0) (a b s t : R)
    (h : 4*s*a + 3*b = 0) (ha : s*a = 0)
    (g : t + 2*a = 0) (ht : t = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply factor2 h5
    linear_combination g - ht
  · linear_combination 2*h - 8*ha - b*h5

#print axioms edge
#print axioms triangle
#print axioms polar
#print axioms factor3
#print axioms factor2
#print axioms mixed
end AJT.Cubic
