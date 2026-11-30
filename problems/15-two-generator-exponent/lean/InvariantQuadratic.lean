import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic

namespace InvariantQuadratic

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

/-- A quadratic function constant on nonzero inputs vanishes whenever the
input admits three vectors with all seven nonempty sums nonzero. The
hypotheses only use additivity of the polarization in its second argument. -/
theorem eq_zero_of_constant_on_nonzero
    (q : A → C) (polar : A → A → C)
    (q_zero : q 0 = 0)
    (quadratic : ∀ x y, q (x + y) = q x + q y + polar x y)
    (polar_add : ∀ x y z, polar x (y + z) = polar x y + polar x z)
    (constant : ∀ x y, x ≠ 0 → y ≠ 0 → q x = q y)
    (x y z : A) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + y ≠ 0) (hxz : x + z ≠ 0) (hyz : y + z ≠ 0)
    (hxyz : x + (y + z) ≠ 0) :
    ∀ a, q a = 0 := by
  have polar_value (w : A) (hw : w ≠ 0) (hxw : x + w ≠ 0) :
      q x + polar x w = 0 := by
    have h := quadratic x w
    rw [constant (x + w) x hxw hx, constant w x hw hx, add_assoc] at h
    exact add_left_cancel (h.symm.trans (add_zero (q x)).symm)
  have py := polar_value y hy hxy
  have pz := polar_value z hz hxz
  have pyz := polar_value (y + z) hyz hxyz
  rw [polar_add, ← add_assoc, py, zero_add] at pyz
  have hzero : q x = 0 := by simpa [pyz] using pz
  intro a
  by_cases ha : a = 0
  · simpa [ha] using q_zero
  · exact (constant a x ha hx).trans hzero

/-- The three proper subspace-stabilizer order formulas for `GL₄(2)`
have no factor of five. The block order in dimension two is 6, and in
dimension three it is 168. -/
theorem parabolic_orders_not_divisible_by_five :
    ¬ 5 ∣ 2 ^ (1 * 3) * 1 * 168 ∧
    ¬ 5 ∣ 2 ^ (2 * 2) * 6 * 6 ∧
    ¬ 5 ∣ 2 ^ (3 * 1) * 168 * 1 := by decide

#print axioms eq_zero_of_constant_on_nonzero
#print axioms parabolic_orders_not_divisible_by_five

end InvariantQuadratic
