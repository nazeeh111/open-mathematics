import Direct.TollDrop

/-! A finite price bound proved over integers without limits or analytic estimates. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {r d n a b t : ℕ}

/-- A charged step consumes a positive integer weight. Between such
steps the weight can decrease further. We include the last charge. -/
inductive Charges (d : ℕ) : ℕ → ℕ → Prop
  | done (a) : Charges d a 0
  | skip {a b n} (le : b ≤ a) (rest : Charges d b n) : Charges d a n
  | pay {a b n} (pos : 0 < a) (dec : falling d a b) (rest : Charges d b n) :
      Charges d a (n+1)

theorem Charges.empty (bill : Charges d a n) (e : a = 0) : n = 0 := by
  induction bill with
  | done => rfl
  | skip _ _ h => exact h (by omega)
  | pay => omega

theorem falling.step (p : 0 < d) (h : falling d a b) (t : ℕ) :
    (d+(t+1))*b ≤ (d+t)*a := by
  have x := h.le p
  have y := Nat.mul_le_mul_left t x
  unfold falling at h
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem Charges.partial (p : 0 < d) (bill : Charges d a n)
    (t : ℕ) (small : t < d) (r : ℕ) (limit : (d+t)*a ≤ d*2^r) :
    n+t ≤ d*(r+1) := by
  induction bill generalizing t r with
  | done => rw [Nat.mul_add,Nat.mul_one]; omega
  | skip le _ h => exact h t small r ((Nat.mul_le_mul_left _ le).trans limit)
  | @pay x y n _ dec tail ih =>
    have m := (dec.step p t).trans limit
    by_cases full : t+1 = d
    · rw [full,Nat.add_mul,← Nat.mul_two, Nat.mul_assoc] at m
      have q := Nat.le_of_mul_le_mul_left m p
      cases r with
      | zero =>
        simp only [pow_zero] at q
        rw [tail.empty (by omega),Nat.mul_one]
        omega
      | succ r =>
        rw [pow_succ] at q
        have step := ih 0 p r (by simp only [Nat.add_zero]; exact Nat.mul_le_mul_left _ (by omega))
        rw [Nat.mul_succ]
        omega
    have := ih (t+1) (by omega) r m
    omega

theorem Charges.limit (bill : Charges d a n) (p : 0 < d) (size : a ≤ 2^r) :
    n ≤ d * (r+1) :=
  bill.partial p 0 p r (by simpa using Nat.mul_le_mul_left d size)

end Direct.Toll
