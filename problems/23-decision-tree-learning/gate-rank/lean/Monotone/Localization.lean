import Monotone.Transcript
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Numerical separation in the localized sign test. The input inequalities
are the polynomial extrapolation and the upper and lower kernel estimates.
The argument here uses rational numbers. -/
namespace CubeTree.Locale

theorem far_base (r k : ℚ) (hr : 3/4 ≤ r) (hk : 0 ≤ k)
    (bound : 9*r*k ≤ 1) : 320*r*k^4 < (2/3:ℚ)^4 := by
  have small : k ≤ 4/27 := by nlinarith
  calc
    _ = (9*r*k)*(320/9*k^3) := by ring
    _ ≤ 1*(320/9*k^3) := mul_le_mul_of_nonneg_right bound
      (mul_nonneg (by norm_num) (pow_nonneg hk _))
    _ ≤ 1*(320/9*(4/27:ℚ)^3) := by
      simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk small 3)
        (show (0:ℚ) ≤ 320/9 by norm_num)
    _ < _ := by norm_num

theorem exclude (d : ℕ) (hd : 0 < d) (A r k v u a : ℚ)
    (ha : 0 < A) (hr : 3/4 ≤ r) (hk : 0 ≤ k) (bound : 9*r*k ≤ 1)
    (growth : v ≤ A*(320*r)^d) (near : A ≤ u) (low : 2/3 ≤ a) :
    v*k^(4*d) < u*a^(4*d) := by
  have hn : 0 ≤ (2/3:ℚ) := by norm_num
  have pos : 0 ≤ r := by linarith
  calc
    _ ≤ (A*(320*r)^d)*k^(4*d) := mul_le_mul_of_nonneg_right growth (pow_nonneg hk _)
    _ = A*(320*r*k^4)^d := by rw [mul_pow (320*r) (k^4) d, ← pow_mul, mul_assoc]
    _ < A*((2/3:ℚ)^4)^d := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (far_base r k hr hk bound)
        (mul_nonneg (mul_nonneg (by norm_num) pos) (pow_nonneg hk _)) hd.ne') ha
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul near (pow_le_pow_left₀ hn low _) (pow_nonneg hn _)
        (ha.le.trans near)

theorem new_mass (M d F B : ℚ) (hm : 0 ≤ M) (hd : 1 ≤ d)
    (frozen : F ≤ 32*d*M) (single : B ≤ 5*12^2*d^2*M) :
    4*M + F + B ≤ (28*d)^2*M := by
  have ds : d ≤ d^2 := by nlinarith
  have add : 4 + 32*d + 5*12^2*d^2 ≤ (28*d)^2 := by linarith
  linarith [mul_le_mul_of_nonneg_right add hm]


end CubeTree.Locale
