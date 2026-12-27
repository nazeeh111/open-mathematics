import Direct.PilotChild

/-! An exponential budget inequality for arbitrary numbers of requested children. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {P K t c V d : ℕ}

/-- The extra factor 2^144 is available from either the number of
heavy requests or the ratio V/P. -/
theorem margin (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ c) :
    2^144 * P^144 ≤ 2^(72*c)*V^144 := by
  rcases choice with small | many
  · rw [← mul_pow]
    exact (Nat.pow_le_pow_left small 144).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_left limit _)

theorem spare (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ c)
    (fees : 2^(K+72*c) ≤ P^162) (bet : 2^d*P ≤ 2*V)
    (loss : t ≤ 18*d) : 2^(K+t+126) ≤ V^162 := by
  have bets : 2^t * P^18 ≤ 2^18 * V^18 := by
    have u := Nat.pow_le_pow_left bet 18
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm d] at u
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) loss)).trans u
  have p : 0 < P := by
    have b : 0 < P^162 := lt_of_lt_of_le (by positivity) fees
    exact Nat.pos_of_ne_zero (by intro h; rw [h,zero_pow (by decide : 162 ≠ 0)] at b; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(72*c)*P^18 by positivity)
  calc
    _ = 2^(K+72*c) * (2^t*P^18) * 2^126 := by
      simp only [pow_add]
      ac_rfl
    _ ≤ P^162 * (2^18 * V^18) * 2^126 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul fees bets)
    _ = (2^144 * P^144) * V^18 * P^18 := by
      rw [show (162:ℕ) = 144+18 by decide, pow_add,
        show (144:ℕ) = 18+126 by decide, pow_add 2 18 126]
      ac_rfl
    _ ≤ (2^(72*c)*V^144)*V^18*P^18 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (margin limit choice))
    _ = V^162*(2^(72*c)*P^18) := by
      rw [show (162:ℕ) = 144+18 by decide, pow_add V]
      ac_rfl

end Direct.Pilot
