import Monotone.Rank
import Mathlib.Tactic.Ring

/-! Propagating the fee with a common positive integer scale. -/
namespace CubeTree.Powered

theorem absorb {P v c : ℕ} (L : ℕ) (fits : P ≤ v) (gap : 2*P ≤ v ∨ 2 ≤ c) :
    2^(8*L) * P^(8*L) ≤ 2^(4*L*c) * v^(8*L) := by
  rcases gap with small|many
  · rw [← mul_pow]
    exact (Nat.pow_le_pow_left small _).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  · have enough : 8*L ≤ 4*L*c := by
      have k := Nat.mul_le_mul_left (4*L) many
      omega
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) enough)
      (Nat.pow_le_pow_left fits _)

theorem spare {L t k c P v : ℕ} (pos : 0 < P) (fits : P ≤ v)
    (gap : 2*P ≤ v ∨ 2 ≤ c) (paid : 2^(k+4*L*c) ≤ P^(9*L))
    (mistakes : 2^t * P^L ≤ (2*v)^L) :
    2^(k+t+7*L) ≤ v^(9*L) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(4*L*c) * P^L from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pos))
  calc
    _ = 2^(k+4*L*c) * (2^t*P^L) * 2^(7*L) := by
      simp only [pow_add]
      ring
    _ ≤ P^(9*L) * (2*v)^L * 2^(7*L) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul paid mistakes)
    _ = (2^(8*L) * P^(8*L)) * (P^L * v^L) := by
      rw [mul_pow,show 9*L = 8*L+L by omega, pow_add,
          show 8*L = L+7*L by omega, pow_add]
      ring
    _ ≤ (2^(4*L*c) * v^(8*L)) * (P^L * v^L) :=
      Nat.mul_le_mul_right _ (absorb L fits gap)
    _ = _ := by
      rw [show 9*L = 8*L+L by omega, pow_add]
      ring

theorem large {L k t u w : ℕ} (extra : t ≤ L)
    (child : 2^(k+6*L) ≤ u^L) (parent : 2*u ≤ w) :
    2^(k+t+6*L) ≤ w^L := by
  calc
    _ ≤ 2^(L+(k+6*L)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^L * 2^(k+6*L) := pow_add _ _ _
    _ ≤ 2^L * u^L := Nat.mul_le_mul_left _ child
    _ = (2*u)^L := (mul_pow _ _ _).symm
    _ ≤ w^L := Nat.pow_le_pow_left parent _

theorem close {t C P v : ℕ} (many : v < 2*P)
    (payment : 2^t * P^C ≤ (2*v)^C) : t ≤ 2*C := by
  by_contra excess
  have pos : 0 < P := by omega
  have le : 2^t * P^C ≤ 2^(2*C) * P^C := by
    apply payment.trans
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have lt : 2^(2*C) < 2^t :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos pos))) le

end CubeTree.Powered
