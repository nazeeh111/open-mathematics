import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-! Algebra used at a gap with two simple poles. -/
namespace FourPoles
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- After shifting the negative exponents of the skew Laurent polynomial
by m, it cannot cancel an ordinary polynomial across a nonzero constant. -/
theorem separated {K : Type*} [Field K] (htwo : (2 : K) ≠ 0)
    {m : ℕ} {A B F : K[X]} (a : A.coeff 0 ≠ 0)
    (span : F.natDegree ≤ 2*m)
    (skew : ∀ i ≤ 2*m, F.coeff i = -F.coeff (2*m-i))
    (eq : A * F = B * X^m) : F = 0 ∧ B = 0 := by
  have an : A ≠ 0 := by
    intro z
    exact a (by rw [z, coeff_zero])
  by_cases f : F = 0
  · rw [f, mul_zero] at eq
    exact ⟨f, (mul_eq_zero.mp eq.symm).resolve_right (pow_ne_zero _ X_ne_zero)⟩
  have bn : B ≠ 0 := by
    intro z
    exact mul_ne_zero an f (by rw [eq, z, zero_mul])
  have td := congrArg natTrailingDegree eq
  rw [natTrailingDegree_mul an f, natTrailingDegree_eq_zero.mpr (Or.inr a),
      zero_add, natTrailingDegree_mul_X_pow bn] at td
  exfalso
  apply f
  ext i
  rw [coeff_zero]
  by_cases hi : 2*m < i
  · exact coeff_eq_zero_of_natDegree_lt (span.trans_lt hi)
  have flip := skew i (by omega)
  rcases lt_trichotomy i m with h|h|h
  · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  · have same : 2*m-i = i := by omega
    rw [same] at flip
    have cancel : (2 : K) * F.coeff i = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp flip
    exact (mul_eq_zero.mp cancel).resolve_left htwo
  · rw [flip, coeff_eq_zero_of_lt_natTrailingDegree (p := F) (n := 2*m-i) (by omega),
        neg_zero]

/-- If a product of two Gaussian rotations has zero first coordinate,
its norm is a square. The reduced second coordinate then detects a unit. -/
theorem diagonal {K : Type*} [Field K] {a b u v : K}
    (unit : a^2 + b^2 ≠ 0) (diag : a*u-b*v = 0)
    (singular : u^2+v^2 = 0) : u = 0 ∧ v = 0 := by
  have h : (a*u-b*v)^2 + (a*v+b*u)^2 = (a^2+b^2)*(u^2+v^2) := by ring
  rw [diag, singular, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  have off := (pow_eq_zero h)
  constructor
  · apply (mul_eq_zero.mp (show (a^2+b^2)*u = 0 from ?_)).resolve_left unit
    calc
      _ = a*(a*u-b*v) + b*(a*v+b*u) := by ring
      _ = 0 := by rw [diag, off, mul_zero, mul_zero, add_zero]
  · apply (mul_eq_zero.mp (show (a^2+b^2)*v = 0 from ?_)).resolve_left unit
    calc
      _ = a*(a*v+b*u) - b*(a*u-b*v) := by ring
      _ = 0 := by rw [diag, off, mul_zero, mul_zero, sub_zero]

/-- The ordinary norm and the two coordinates of a pair of rotations. -/
theorem endpoint_norm {R : Type*} [CommRing R] (s t : R) :
    (1-s*t)^2 + (s+t)^2 = (1+s^2)*(1+t^2) := by ring

#print axioms separated
#print axioms diagonal
#print axioms endpoint_norm
end FourPoles
