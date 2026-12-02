import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

namespace LOCC.QutritCompression

variable {G : Type*} [Group G]

def translation (a c : G) : G := c * a⁻¹

def firstConjugate (a c : G) : G := a * translation a c * a⁻¹

def secondConjugate (a c : G) : G := a^2 * translation a c * (a^2)⁻¹

/-- The three translations multiply to the identity in their cyclic order. -/
theorem translations_cyclic (a c : G) (a_order : a^3 = 1) (c_order : c^3 = 1) :
    translation a c * firstConjugate a c * secondConjugate a c = 1 := by
  calc
    _ = (c * c * c) * (a^3)⁻¹ := by
      unfold firstConjugate secondConjugate translation
      group
    _ = 1 := by
      rw [a_order, inv_one, mul_one]
      simpa only [pow_succ, pow_zero, one_mul] using c_order

/-- The reversed adjacent pair has the same product, using the third
    triangle relation rather than the order of c. -/
theorem translations_swapped (a c : G) (a_order : a^3 = 1) (ac_order : (a*c)^3 = 1) :
    firstConjugate a c * translation a c * secondConjugate a c = 1 := by
  have square_inverse : (a⁻¹)^2 = a := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_left
    simpa only [pow_succ'] using a_order
  calc
    _ = a * c * (a⁻¹)^2 * c * a * c * (a^3)⁻¹ := by
      unfold firstConjugate secondConjugate translation
      group
    _ = (a*c)^3 := by
      rw [square_inverse, a_order, inv_one, mul_one]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = 1 := ac_order

/-- The two generators of the translation part of the triangle group commute. -/
theorem translations_commute (a c : G) (a_order : a^3 = 1)
    (c_order : c^3 = 1) (ac_order : (a*c)^3 = 1) :
    Commute (translation a c) (firstConjugate a c) := by
  show translation a c * firstConjugate a c = firstConjugate a c * translation a c
  apply mul_right_cancel (b := secondConjugate a c)
  rw [translations_cyclic a c a_order c_order, translations_swapped a c a_order ac_order]

#print axioms translations_cyclic
#print axioms translations_swapped
#print axioms translations_commute

end LOCC.QutritCompression
