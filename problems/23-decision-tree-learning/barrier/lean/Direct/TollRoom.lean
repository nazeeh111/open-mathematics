import Direct.TollCeiling
import Direct.TollControl

/-! Translate a surviving child's price to an allowance for both sides and a pin error. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {k c u v w b n m : ℕ}

def room (k c u : ℕ) := c-u+17+9*binary k

theorem top_price (cap : v^9 ≤ 2^(c+7)) (w : ℕ) (p : w ≤ (2*k*v)^9) (u : ℕ) :
    w ≤ 2^(room k c u + (u-1)) := by
  apply p.trans
  rw [Nat.mul_pow,Nat.mul_pow]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (binary_up k) 9)) cap).trans
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  unfold room
  omega

theorem residual_price (cap : v^9 ≤ 2^(c+7)) (p : b * 2^(u-1) ≤ (2*k*v)^9) :
    binary b ≤ room k c u := by
  have eq := top_price cap _ p u
  rw [pow_add] at eq
  exact binary_le (Nat.le_of_mul_le_mul_right eq (pow_pos (by decide : 0 < (2:ℕ)) _))

theorem room_bill (pk : 0 < k) (strict : u < c)
    (start : n ≤ 2*k*(room k c u+1)) (finish : m ≤ 2*k*(room k c u+1)) :
    1+n+m ≤ scale k * (c-u) := by
  have t := Nat.le_mul_of_pos_right (binary k) (show 0 < c-u by omega)
  have one : 1 ≤ 2*k := by omega
  calc
    _ ≤ 2*k * (1 + (room k c u+1) + (room k c u+1)) := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
    _ ≤ 2*k * (2 * (22+9*binary k) * (c-u)) := by
      apply Nat.mul_le_mul_left
      unfold room
      rw [Nat.mul_assoc 2 (22+9*binary k) (c-u),Nat.add_mul 22 _ _,Nat.mul_assoc 9 (binary k) (c-u)]
      omega
    _ = _ := by unfold scale; ring

end Direct.Toll
