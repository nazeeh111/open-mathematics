import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-! The divided polynomial identity at a simple singular rotation.
The surrounding matrix calculation and the hypotheses on the two
orders are proved in the paper. -/
namespace ThreePoles
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
variable (red : R →+* K[X]) (p : R)

def EndCondition (x u : R) : Prop :=
    (red x = 0 → red u ≠ 0) ∧ (red u).coeff 0 = 0 ∧
    (red u ≠ 0 → red x ≠ 0 → (red x).natTrailingDegree ≤ (red u).natTrailingDegree) ∧
    ∀ w, x = p*w → (red w).coeff 0 ≠ 0

private theorem divided
    (rp : red p = 0) (hp : p ≠ 0) {c x y u v : R}
    (hc : red c ≠ 0) (hx : EndCondition red p x u)
    (hy : EndCondition red p y v) (dx : p ∣ x)
    (bad : p*p ∣ x*y + p*c*u*v) : False := by
  have un := hx.1 (by obtain ⟨w,hw⟩ := dx; rw [hw, map_mul, rp, zero_mul])
  obtain ⟨w, hw⟩ := dx
  have w0 := hx.2.2.2 w hw
  obtain ⟨t, ht⟩ := bad
  have step : w*y + c*u*v = p*t := by
    apply mul_left_cancel₀ hp
    rw [mul_add, ← mul_assoc p w, ← hw, ← mul_assoc p (c*u), ← mul_assoc p c,
        ← mul_assoc p p, ht]
  have eq := congrArg red step
  simp only [map_add, map_mul, rp, zero_mul] at eq
  have rel : red w * red y = -(red c * red u * red v) :=
    eq_neg_of_add_eq_zero_left eq
  have wn : red w ≠ 0 := by
    intro h
    exact w0 (by rw [h, coeff_zero])
  have vn : red v ≠ 0 := by
    intro zero
    rw [zero, mul_zero, neg_zero] at rel
    exact hy.1 ((mul_eq_zero.mp rel).resolve_left wn) zero
  have yn : red y ≠ 0 := by
    intro h
    rw [h, mul_zero] at rel
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc un) vn)) rel.symm
  have deg := congrArg natTrailingDegree rel
  rw [natTrailingDegree_neg, natTrailingDegree_mul wn yn,
      natTrailingDegree_mul (mul_ne_zero hc un) vn,
      natTrailingDegree_mul hc un,
      natTrailingDegree_eq_zero.mpr (Or.inr w0), zero_add] at deg
  have pos : (red u).natTrailingDegree ≠ 0 := by
    intro h
    exact (natTrailingDegree_eq_zero.mp h).elim un (fun ne => ne hx.2.1)
  have small := hy.2.2.1 vn yn
  omega

theorem simple_separation
    (kernel : ∀ x, red x = 0 ↔ p ∣ x) (hp : p ≠ 0)
    {c x y u v : R} (hc : red c ≠ 0)
    (hx : EndCondition red p x u) (hy : EndCondition red p y v) :
    ¬ p*p ∣ x*y + p*c*u*v := by
  intro bad
  have rp := (kernel p).mpr (dvd_refl p)
  have pair : red x * red y = 0 := by
    obtain ⟨t, ht⟩ := bad
    have e := congrArg red ht
    simpa only [map_add, map_mul, rp, zero_mul, add_zero] using e
  rcases mul_eq_zero.mp pair with h|h
  · exact divided red p rp hp hc hx hy ((kernel x).mp h) bad
  · apply divided red p rp hp hc hy hx ((kernel y).mp h)
    rw [mul_comm y x, mul_right_comm (p*c) v u]
    exact bad

omit [IsDomain R] in
/-- Contract a rotation at an interior cut, retaining its norm correction. -/
theorem singular_product (a b s t z : R) :
    a * (s-z*t) + b * (z*s+t) =
      (a+b*z) * (s-z*t) + (1+z^2)*b*t := by ring

#print axioms simple_separation
#print axioms singular_product
end ThreePoles
