import Direct.CrownLedger

/-! Doubling, monotonicity and multiplication of the integer bounds. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f g h : Fb I}

theorem bank_compare (p : V g ≤ V f) (t : ∀ b, U b g ≤ U b f) : bank g ≤ bank f :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left p _) (t false)) (t true)

theorem bank_by (f : Fb I) (b : Bool) : bank f = V f ^ 6 * V f * U b f * U (!b) f := by
  cases b <;> simp only [bank,Bool.not_true,Bool.not_false] <;> ring

theorem bank_double {b : Bool} (p : V g ≤ V f) (q : U b g ≤ V f)
    (d : 2 * V g ≤ U b f) (t : U (!b) g ≤ U (!b) f) : 2 * bank g ≤ bank f := by
  rw [bank_by g b,bank_by f b]
  calc
    _ = V g ^ 6 * U b g * (2 * V g) * U (!b) g := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left p _) q) d) t

theorem bank_half (p : 0 < V g) (a : 2 * V g ≤ V f) :
    2 * bank g ≤ bank f := by
  calc
    _ ≤ 2 * (4 * V g ^ 9) := Nat.mul_le_mul_left _ (maximum_bank _ p)
    _ = 8 * V g ^ 9 := by ring
    _ ≤ 2^9 * V g ^ 9 := Nat.mul_le_mul_right _ (by decide)
    _ = (2 * V g)^9 := by rw [mul_pow]
    _ ≤ V f ^ 9 := Nat.pow_le_pow_left a 9
    _ ≤ _ := minimum_bank _

theorem bank_product (pg : 0 < V g) (ph : 0 < V h) (p : V g * V h ≤ V f) :
    bank g * bank h ≤ 16 * bank f := by
  calc
    _ ≤ 4 * V g ^ 9 * (4 * V h ^ 9) := Nat.mul_le_mul (maximum_bank g pg) (maximum_bank h ph)
    _ = 16 * (V g * V h)^9 := by ring
    _ ≤ 16 * V f ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _)
    _ ≤ _ := Nat.mul_le_mul_left _ (minimum_bank _)

end Direct.Crown
