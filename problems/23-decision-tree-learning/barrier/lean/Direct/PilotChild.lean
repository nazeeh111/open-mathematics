import Direct.PilotBranch

/-! Scaling the directional potential and accounting for a large child. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {K B W V : ℕ}

/-- In the invariant the child fee already has 108 spare units.
The comparison B ≤ 4 V^9 consumes 36 of them. -/
theorem child (fee : 2^(K+108) ≤ B^18) (bound : B ≤ 4*V^9) :
    2^(K+72) ≤ V^162 := by
  have b := fee.trans (Nat.pow_le_pow_left bound 18)
  rw [show K+108 = K+72+36 by omega, pow_add, mul_pow, ← pow_mul, mul_comm (4^18)] at b
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^36 by decide)
  exact b

theorem roll {I : Type} (S : Finset I) (k v : I → ℕ)
    (h : ∀ i ∈ S, 2^(k i+72) ≤ v i^162) :
    2^((∑ i ∈ S, k i) + 72*S.card) ≤ (∏ i ∈ S, v i)^162 := by
  have m := prod_le_prod' h
  rw [prod_pow, prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul,
    mul_comm S.card] at m
  exact m

/-- A noncubical enabling region pays for the extra mistakes. -/
theorem gain {H t : ℕ} (fee : 2^(K+108) ≤ B^18)
    (step : 2*B ≤ H) (loss : t ≤ 18) :
    2^(K+t+108) ≤ H^18 := by
  calc
    _ ≤ 2^(18+(K+108)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (2*B)^18 := by rw [pow_add,mul_pow]; exact Nat.mul_le_mul_left _ fee
    _ ≤ _ := Nat.pow_le_pow_left step _

theorem exceptional {d : ℕ}
    (cost : 2^d*W ≤ 2*V) (large : V < 2*W) : d ≤ 1 := by
  by_contra! h
  have a := Nat.mul_le_mul_right W (Nat.pow_le_pow_right
    (show (1:ℕ) ≤ 2 by decide) (show 2 ≤ d from h))
  have b : 4*W ≤ 2*V := a.trans cost
  omega

end Direct.Pilot
