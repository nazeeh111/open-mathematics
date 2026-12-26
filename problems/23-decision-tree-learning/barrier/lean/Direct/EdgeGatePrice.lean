import Direct.TollOuter

/-! Strong requests, zero encodings, and the fourth power at a leaf. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024

variable {d B h z e r : ℕ}

/-- Q is a product of the cherry counts of the relevant strong requests.
Weak zero answers are counted by z. -/
def charged (e B h z : ℕ) : Prop :=
  2^(e+137*h) ≤ B^512 * 2^(4*z)

theorem extend_charge (a : charged e B h z) {k v : ℕ} (fee : 2^(k+140) ≤ v^512) :
    charged (e+(k+3)) (B*v) (h+1) z := by
  unfold charged at a ⊢
  rw [show e + (k + 3) + 137 * (h + 1) = (e + 137*h)+(k+140) by omega,
    pow_add, mul_pow]
  exact (Nat.mul_le_mul a fee).trans (by rw [mul_right_comm])

theorem weak_charge {k o A : ℕ}
    (balance : o + A ≤ z + h) (demand : e ≤ k + h + 2*(z+o)+A)
    (prices : 2^(k+140*h) ≤ B^512) :
    charged e B h z := by
  calc
    2^(e+137*h) ≤ (2:ℕ)^((k+140*h)+4*z) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ B^512 * 2^(4*z) := by rw [pow_add]; exact Nat.mul_le_mul_right _ prices

/-- If the path also determined slots that had already become
irrelevant for the profile, they cost no fee but give more dilution. -/
theorem inflate_charge (a : charged e B h z)
    {u w Q : ℕ} (s : h ≤ u) (t : z ≤ w) (large : B*2^(u-h) ≤ Q) :
    charged e Q u w := by
  unfold charged at a ⊢
  calc
    2^(e+137*u) ≤ (2:ℕ)^((e+137*h)+(u-h)*512) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(e+137*h) * (2^(u-h))^512 := by rw [pow_add, pow_mul]
    _ ≤ (B^512*2^(4*z))*(2^(u-h))^512 := Nat.mul_le_mul_right _ a
    _ = (B*2^(u-h))^512 * 2^(4*z) := by rw [mul_pow, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left large _)
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- Clear denominators before taking the moment. The integer quotient
rounds the exponent down, avoiding any real powers. -/
theorem dilute (a : charged e B h z) {m n l : ℕ}
    (p : m*B*2^z ≤ n) (lbound : l ≤ z) :
    2^(h+l) * (m^4 * 2^(e/128)) ≤ n^4 := by
  apply (Nat.pow_le_pow_iff_left (show 128 ≠ 0 by decide)).mp
  calc
    _ = m^512 * (2:ℕ)^((h+l+e/128)*128) := by
      rw [mul_left_comm, ← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ m^512 * 2^((e+137*h)+508*z) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ m^512 * ((B^512 * 2^(4*z))*2^(508*z)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)
    _ = (m*B*2^z)^512 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, ← pow_add, mul_assoc,
          show 4*z+508*z=z*512 by omega]
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_left p _

end Direct.GraphGate
