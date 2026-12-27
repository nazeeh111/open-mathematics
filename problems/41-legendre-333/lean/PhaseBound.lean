import TripLag

/-! The numerical core of the bound for unequal rotation slopes.
All identities here are over an arbitrary linearly ordered field.
The variables p,q,r are the squared moduli of the two known blocks
and the real part of F. The variables z,v are squared moduli. -/
namespace Legendre.Trip.Phase
set_option maxHeartbeats 1800000

theorem dominant {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q r z v : K) (hp : 0 < p) (hq : 0 < q) (hne : q ≠ p)
    (hr : r^2 ≤ p*q)
    (hv : (q-p)^2 * v = p*q*(p+q-2*r))
    (hz : (q-p)^2 * z = p*q*(p+q-2*r) +
        (p+q)*((q-p)^2+2*(p+q)*(p+q-2*r))) :
    17*(p+q) < 8*z ∧ p+q+9*v < z ∧ 0 < v := by
  have hq0 : 0 < (q-p)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hs : 0 < p+q := add_pos hp hq
  have hh : 0 < p+q-2*r := by
    by_contra! h
    have h1 : p+q ≤ 2*r := by linarith
    have h2 := mul_self_le_mul_self (le_of_lt hs) h1
    nlinarith only [hr,hq0,h2]
  have z0 : z = p+q+9*v+2*(p+q-2*r) := by
    apply mul_left_cancel₀ (ne_of_gt hq0)
    rw [hz]
    linear_combination -9*hv
  refine ⟨?_, by linarith only [z0,hh], ?_⟩
  · have pos := mul_pos (sq_pos_of_pos hh) (show 0 < 7*(p+q)-4*r by linarith only [hh,hs])
    have nn := mul_nonneg (show 0 ≤ 44*(p+q)-16*r by linarith only [hh,hs])
      (sub_nonneg.mpr hr)
    apply (mul_lt_mul_left hq0).mp
    rw [show (q-p)^2 * (8*z) = 8*((q-p)^2*z) by ring, hz]
    linarith only [pos,nn]
  · apply (mul_lt_mul_left hq0).mp
    rw [mul_zero,hv]
    exact mul_pos (mul_pos hp hq) hh

theorem sizes (m n f : ℤ)
    (hs : 56 ≤ m+n) (hn : n ≤ 37)
    (hf : f ≤ 167) (ht : 17*(37*m-f) ≤ 8*37*n) :
    (m = 19 ∧ n = 37 ∧ 59 ≤ f) ∨
    (m = 20 ∧ n = 36 ∧ 114 ≤ f) ∨
    (m = 20 ∧ n = 37 ∧ 96 ≤ f) ∨
    (m = 21 ∧ n = 36 ∧ 151 ≤ f) ∨
    (m = 21 ∧ n = 37 ∧ 133 ≤ f) := by omega

theorem few_orbits (m n f count : ℤ)
    (hm : 19 ≤ m) (hn : n ≤ 37) (hf : f ≤ 167)
    (hc : 0 < count) (ht : 333*count ≤ 37*(n-m)+f) :
    count = 1 ∨ count = 2 := by omega

end Legendre.Trip.Phase
