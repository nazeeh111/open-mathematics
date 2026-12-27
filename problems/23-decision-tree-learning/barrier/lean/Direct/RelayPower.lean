import Direct.PilotBranch

/-! Reserving units of the fee at a common arbitrary scale. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {B H P V F t L : ℕ}

theorem lift_fee (fee : 2^(F+6*L) ≤ B^L) (vol : B ≤ 4*V^9) :
    2^(F+4*L) ≤ V^(9*L) := by
  have a := fee.trans (Nat.pow_le_pow_left vol L)
  rw [show F+6*L = F+4*L+2*L by omega,pow_add,mul_pow,
    show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_mul,mul_comm (2^(2*L))] at a
  exact Nat.le_of_mul_le_mul_right a (by positivity)

theorem add_fees {I : Type} (S : Finset I) (k v : I → ℕ)
    (h : ∀ i ∈ S, 2^(k i+4*L) ≤ v i^(9*L)) :
    2^((∑ i ∈ S, k i) + 4*L*S.card) ≤ (∏ i ∈ S, v i)^(9*L) := by
  have m := prod_le_prod' h
  rw [prod_pow,prod_pow_eq_pow_sum,sum_add_distrib,sum_const,smul_eq_mul,
    mul_comm S.card] at m
  exact m

theorem giant (fee : 2^(F+6*L) ≤ B^L) (volume : 2*B ≤ H)
    (loss : t ≤ L) : 2^(F+t+6*L) ≤ H^L := by
  calc
    _ ≤ 2^(L+(F+6*L)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (2*B)^L := by rw [pow_add,mul_pow]; exact Nat.mul_le_mul_left _ fee
    _ ≤ _ := Nat.pow_le_pow_left volume _

theorem root (fee : 2^(F+6*L) ≤ B^L) (vol : B ≤ 4*V^9)
    {b : ℕ} (cap : V ≤ 2^b) : F ≤ 9*L*b := by
  have a := (lift_fee fee vol).trans (Nat.pow_le_pow_left cap (9*L))
  rw [← pow_mul,mul_comm b] at a
  have k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  omega

end Direct.Relay
