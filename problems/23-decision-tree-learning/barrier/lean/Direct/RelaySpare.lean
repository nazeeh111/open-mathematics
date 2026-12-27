import Direct.RelayPower

/-! A uniform composition inequality for the new scales. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {P K t c V L : ℕ}

theorem room (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ c) :
    2^(8*L) * P^(8*L) ≤ 2^(4*L*c)*V^(8*L) := by
  rcases choice with small | many
  · rw [← mul_pow]
    exact (Nat.pow_le_pow_left small _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have e : 8*L ≤ 4*L*c := by
    calc
      _ = 4*L*2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ many
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) e) (Nat.pow_le_pow_left limit _)

theorem save (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ c)
    (fees : 2^(K+4*L*c) ≤ P^(9*L)) (loss : 2^t * P^L ≤ (2*V)^L)
    (pos : 0 < P) : 2^(K+t+7*L) ≤ V^(9*L) := by
  rw [mul_pow] at loss
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(4*L*c)*P^L by positivity)
  calc
    _ = 2^(K+4*L*c) * (2^t*P^L) * 2^(7*L) := by
      simp only [pow_add]
      ac_rfl
    _ ≤ P^(9*L) * (2^L * V^L) * 2^(7*L) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul fees loss)
    _ = (2^(8*L) * P^(8*L)) * V^L * P^L := by
      rw [show 9*L = 8*L+L by omega,pow_add P,
        show 8*L = L+7*L by omega, pow_add 2 L]
      ac_rfl
    _ ≤ (2^(4*L*c)*V^(8*L))*V^L*P^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (room limit choice))
    _ = V^(9*L)*(2^(4*L*c)*P^L) := by
      rw [show 9*L = 8*L+L by omega,pow_add V]
      ac_rfl

end Direct.Relay
