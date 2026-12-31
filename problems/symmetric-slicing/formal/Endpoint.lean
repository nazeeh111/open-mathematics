import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebra of the two second variations in the radial minimum proof.
The differentiated integral identities are hypotheses, displayed in
the statement. The inequality about varentropy and the conflicting
second-derivative sign are conclusions.
-/
namespace Slicing.Endpoint

/-- The cap and the density cannot both have nonnegative second variation.
Here t = b P and q = R p in the paper, and z is R times the second
derivative with respect to the cap divided by its interior density. -/
theorem cap_sign (d v m x t q z : ℝ)
    (hd : 0 < d) (hv : 0 < v) (hm : 0 ≤ m) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (support : v ≤ m*x)
    (perturb : 0 ≤ -d*v + 2*v^2)
    (parts : v = d - q*(1+x) - t*m)
    (endpoint : d*z = d*(t - 2 - x) + 2*q*(1+x)^2) :
    d ≤ 2*v ∧ z ≤ -1 := by
  have h : d ≤ 2*v := by
    by_contra! h
    nlinarith [mul_pos hv (sub_pos.mpr h)]
  have h1 : 0 ≤ 1+x := by linarith
  have h2 : d ≤ 2*m*(1+x) := by nlinarith
  have eq : d*z = -d+(1+x)*(d-2*v)+t*(d-2*m*(1+x)) := by
    rw [endpoint, parts]
    ring
  have e1 := mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr h)
  have e2 := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr h2)
  exact ⟨h, le_of_mul_le_mul_left (by linarith) hd⟩

/-- A bounded nonnegative random variable W with mean m, upper endpoint
u and second moment e has variance at most m(u−m). The integral of
W² ≤ uW supplies the one hypothesis. -/
theorem support_variance (m u e : ℝ) (bounded : e ≤ u*m) :
    e-m^2 ≤ m*(u-m) := by nlinarith

#print axioms cap_sign
#print axioms support_variance
end Slicing.Endpoint
