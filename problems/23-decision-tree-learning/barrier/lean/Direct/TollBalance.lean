import Direct.TollTrace

/-! Retain the full terminal weight to pay for any one of several possible continuations. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {d w v n s t : ℕ}

/-- Decreasing integer weights, with the final value recorded. -/
inductive Balance (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | endAt (w : ℕ) : Balance d w 0 w
  | step {w u n v} (fall : falling d w u) (tail : Balance d u n v) :
      Balance d w (n+1) v

theorem Balance.final_le (p : 0 < d) (path : Balance d w n v) : v ≤ w := by
  induction path with
  | endAt => exact le_rfl
  | step cut _ ih => exact ih.trans (cut.le p)

/-- Subtract the surviving number of units in the exponent. -/
theorem Balance.invariant (p : 0 < d) (path : Balance d w n v)
    (keep : 0 < v) (t : ℕ) (small : t < d) (r : ℕ)
    (bound : (d+t)*w ≤ d*(2^r*v)) : n+t ≤ d*r := by
  induction path generalizing t r with
  | endAt w =>
    cases r with
    | zero =>
      rw [pow_zero,one_mul] at bound
      have := Nat.le_of_mul_le_mul_right bound keep
      omega
    | succ r => rw [Nat.mul_succ];omega
  | @step w u n v cut tail ih =>
    have z := (cut.step p t).trans bound
    by_cases last : t+1 = d
    · rw [last,Nat.add_mul,← Nat.mul_two,Nat.mul_assoc] at z
      have l := Nat.le_of_mul_le_mul_left z p
      cases r with
      | zero =>
        rw [pow_zero,one_mul] at l
        have := tail.final_le p
        omega
      | succ r =>
        rw [pow_succ,Nat.mul_right_comm] at l
        have low : u ≤ 2^r*v := by omega
        have m := ih keep 0 p r (by simpa using Nat.mul_le_mul_left d low)
        rw [Nat.mul_succ];omega
    have := ih keep (t+1) (by omega) r z
    omega

theorem Balance.bound (p : 0 < d) (path : Balance d w n v)
    (lo : 2^s ≤ v) (hi : w ≤ 2^(t+s)) : n ≤ d*t := by
  rw [pow_add] at hi
  have z := hi.trans (Nat.mul_le_mul_left (2^t) lo)
  have good := (pow_pos (by decide : 0 < (2:ℕ)) s).trans_le lo
  exact path.invariant p good 0 p t (by simpa using Nat.mul_le_mul_left d z)

end Direct.Toll
