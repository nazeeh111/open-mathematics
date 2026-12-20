import Direct.OverlapRates

/-! Integer comparison for the optimizing probability, including width one. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

theorem rate_ratio (w k s r : ℕ) (half : k = w/2) (cap : r+s ≤ w) :
    r*k^k*(k+1)^s ≤ (w-k)*(k+1)^k*k^s := by
  by_cases empty : r = 0
  · simp [empty]
  by_cases zero : k = 0
  · have hs : s = 0 := by omega
    have hw : w = 1 := by omega
    have hr : r = 1 := by omega
    simp [hs,hw,hr,zero]
  have pos : 0 < k^w := Nat.pow_pos (by omega)
  have lhs : k^(w-s)*k^s = k^w := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have rhs : k^(w-k)*k^k = k^w := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc
    _ ≤ (w-s)*k^k*(k+1)^s*k^w :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    _ = numerator w k s*(k^s*k^k) := by
      unfold numerator
      conv => lhs; rw [← lhs]
      ring
    _ ≤ numerator w k k*(k^s*k^k) :=
      Nat.mul_le_mul_right _ (peak w k s half (by omega))
    _ = _ := by
      unfold numerator
      conv => rhs; rw [← rhs]
      ring

variable {U : Type} [Fintype U] [DecidableEq U]

theorem geometric_rate (w k : ℕ) (half : k = w/2)
    (i : U) (R : Finset U) (r : ℕ) (out : i ∉ R) (cap : r + R.card ≤ w) :
    (r*k^k)*Fintype.card (U → Fin (k+1)) ≤
      (univ.filter fun c : U → Fin (k+1) => solo c i R).card*((w-k)*(k+1)^k) := by
  let N := Fintype.card (U → Fin (k+1))
  let V := (retained (k+1) i R).card
  have good := isolate k out
  have pos : 0 < (k+1)^R.card := Nat.pow_pos (Nat.succ_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc
    r*k^k*N*(k+1)^R.card = r*k^k*(k+1)^R.card*N := by ring
    _ ≤ (w-k)*(k+1)^k*k^R.card*N :=
      Nat.mul_le_mul_right _ (rate_ratio w k R.card r half cap)
    _ = (w-k)*(k+1)^k*(N*k^R.card) := by ring
    _ ≤ (w-k)*(k+1)^k*(V*(k+1)^R.card) := Nat.mul_le_mul_left _ good
    _ = V*((w-k)*(k+1)^k)*(k+1)^R.card := by ring

def sharpBudget (t w : ℕ) : ℕ :=
  let k := w / 2
  t*(w-k)*(k+1)^(k+1)/k^k

theorem denominator (k : ℕ) : 0 < k^k := by
  cases k with
  | zero => simp
  | succ k => exact Nat.pow_pos (Nat.succ_pos _)

end Direct.Overlap
