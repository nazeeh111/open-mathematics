import Direct.CrownLedger

/-! Power 512 of the cherry lower bound with reserves for exceptional gates. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024
variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fb I} {k : ℕ}

/-- Exactly V^432 U₀^40 U₁^40, using the previously established bank. -/
def capital (f : Fb I) : ℕ := bank f ^ 40 * V f ^ 152

def paidHere (f : Fb I) (k : ℕ) := 2^(k+220) ≤ capital f

theorem capital_low (f : Fb I) : V f ^ 512 ≤ capital f := by
  have h := Nat.pow_le_pow_left (minimum_bank f) 40
  rw [← pow_mul] at h
  have u := Nat.mul_le_mul_right (V f ^ 152) h
  rw [← pow_add] at u
  exact u

theorem capital_high (h : 0 < V f) : capital f ≤ 2^80 * V f ^ 512 := by
  have b := Nat.mul_le_mul_right (V f ^ 152) (Nat.pow_le_pow_left (maximum_bank f h) 40)
  rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add] at b
  exact b

theorem capital_gain (h : 2 * bank f ≤ bank g) (p : V f ≤ V g) :
    2^40 * capital f ≤ capital g := by
  unfold capital
  rw [← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left p _)

theorem reserve (h : paidHere f k) (p : 0 < V f) :
    2^(k+140) ≤ V f^512 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < (2:ℕ) by decide) 80)
  rw [← pow_add, show 80+(k+140)=k+220 by omega]
  exact le_trans h (capital_high p)

theorem enlarged (h : paidHere f k) (gain : 2 * bank f ≤ bank g) (p : V f ≤ V g) :
    2^(k+260) ≤ capital g := by
  rw [show k+260=40+(k+220) by omega, pow_add]
  exact le_trans (Nat.mul_le_mul_left _ h) (capital_gain gain p)

theorem limit_price (h : paidHere f k) (p : 0 < V f) {a : ℕ} (l : V f ≤ 2^a) :
    k ≤ 512*a := by
  have b := (reserve h p).trans (Nat.pow_le_pow_left l 512)
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at b
  omega

end Direct.GraphGate
