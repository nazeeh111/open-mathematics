import Direct.EdgeGateRow

/-! Recovering the total weight from the fourth moment and a largest price. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 33000
variable {e B v : ℕ}

theorem pointwise (peak : 2^(e+253) ≤ B) (space : v^512 ≤ B) :
    (4*v)^4 * (2^240 * 2^e) ≤ B * 2^(e/128) := by
  apply (Nat.pow_le_pow_iff_left (show 128 ≠ 0 by decide)).mp
  calc
    _ = (v^512) * (2:ℕ)^(1024+(240+e)*128) := by
      rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_pow, pow_add 2 1024,
          show (4:ℕ)^(4*128) = 2^1024 from (pow_mul (2:ℕ) 2 512).symm,
          mul_assoc, mul_left_comm]
    _ ≤ B * 2^((e+253)*127+e/128*128) :=
      Nat.mul_le_mul space (Nat.pow_le_pow_right (by decide) (by omega))
    _ = B * ((2^(e+253))^127 * (2^(e/128))^128) := by
      rw [pow_add, pow_mul, pow_mul 2 (e/128)]
    _ ≤ B * (B^127 * (2^(e/128))^128) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left peak _))
    _ = _ := by rw [← mul_assoc, mul_comm B, ← pow_succ, mul_pow]

/-- Recover the full weight sum with a fixed margin, uniformly
in the cardinality of the input gate. -/
theorem interpolate {J : Type} (C : Finset J) (E : J → ℕ) (pos : 0 < v)
    (space : v^512 ≤ B)
    (peak : ∀ j ∈ C, 2^(E j+253) ≤ B)
    (four : ∑ j ∈ C, 2^(E j / 128) ≤ (4*v)^4) :
    2^240 * (∑ j ∈ C, 2^(E j)) ≤ B := by
  have good : 0 < (4*v)^4 := pow_pos (Nat.mul_pos (by decide) pos) _
  apply Nat.le_of_mul_le_mul_left _ good
  rw [Finset.mul_sum, Finset.mul_sum, mul_comm _ B]
  exact (sum_le_sum fun j h => pointwise (peak j h) space).trans (by
    rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left B four)

end Direct.GraphGate
