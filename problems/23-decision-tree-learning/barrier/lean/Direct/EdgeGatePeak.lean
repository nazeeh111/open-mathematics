import Direct.EdgeGatePrice

/-! A deterministic path bounds the largest profile price. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024
variable {d B h z e v b : ℕ}

theorem pay_weak (a : charged e B h z) (runs : B*2^z ≤ 2*v) :
    2^(e+137*h) ≤ 2^4*(B^508*v^4) := by
  calc
    2^(e+137*h) ≤ B^512 * 2^(4*z) := a
    _ = B^508 * (B * 2^z)^4 := by
      rw [mul_pow, ← mul_assoc, ← pow_add, ← pow_mul, show 4*z=z*4 by omega]
    _ ≤ B^508*(2*v)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left runs 4)
    _ = _ := by rw [mul_pow, mul_left_comm]

theorem ordinary (a : charged e B h z) (runs : B*2^z ≤ 2*v)
    (fits : B ≤ v) (many : 2 ≤ h ∨ 2*B ≤ v) : 2^(e+253) ≤ v^512 := by
  have h₁ := pay_weak a runs
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < (2:ℕ) by decide) 4)
  rw [← pow_add]
  rcases many with l|l
  · calc
      _ ≤ (2:ℕ)^(e+137*h) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := h₁.trans (Nat.mul_le_mul_left _ (by
        rw [show 512 = 508+4 from rfl, pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left fits 508)))
  calc
    _ ≤ (2:ℕ)^(508+(e+137*h)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^508 * (2^4*(B^508*v^4)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ h₁
    _ = 2^4 * ((2*B)^508 * v^4) := by rw [mul_pow, mul_left_comm, mul_assoc (2^508)]
    _ ≤ 2^4 * v^512 := Nat.mul_le_mul_left _ (by
      rw [show 512 = 508+4 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 508))

theorem one_large (r : 2*B > v) (runs : B*2^z ≤ 2*v) : z ≤ 1 := by
  by_contra h
  have u : B * 2^2 ≤ 2*v :=
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ z))).trans runs
  norm_num at u
  omega

theorem giant (r : 2*B > v) (runs : B*2^z ≤ 2*v) (k : ℕ)
    (fee : 2^(k+260) ≤ b) (demand : e ≤ k+3+4*z) :
    2^(e+253) ≤ b := by
  have := one_large r runs
  exact (Nat.pow_le_pow_right (by decide) (by omega : e+253 ≤ k+260)).trans fee

end Direct.GraphGate
