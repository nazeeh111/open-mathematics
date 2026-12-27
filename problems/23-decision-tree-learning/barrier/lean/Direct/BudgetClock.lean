import Direct.BudgetTree

/-! Extreme words and a bound on the size of the table. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

/-- A literal corner test on either of two bounding predicates. -/
theorem extreme_check {α : Type} [PartialOrder α] {l u f : α → Bool}
    (lower : ∀ x, l x ≤ f x) (upper : ∀ x, f x ≤ u x)
    (a : Monotone l) (b : Monotone u) {x y : α} (h : x ≤ y) :
    (l x = true → f y = true) ∧ (u y = false → f x = false) := by
  constructor
  · intro t
    have e := (a h).trans (lower y)
    rw [t] at e
    exact le_antisymm (by cases f y <;> decide) e
  · intro t
    have e := (upper x).trans (b h)
    rw [t] at e
    exact le_antisymm e (by cases f x <;> decide)

/-- Counting the clock records, with old lengths of completed lists kept
as well as those that are still running. -/
theorem finite_bound {d l b A H : ℕ} (one : 1 ≤ H) (take : 2^l * H ≤ A) (clocks : ℕ)
    (small : clocks ≤ 2^(d+l)) :
    (d+1)*H*2^b*3^l*clocks ≤ (d+1)*2^(b+d)*A^2*A := by
  have c : 2^l ≤ A := by
    have p := Nat.mul_le_mul_left (2^l) one
    rw [Nat.mul_one] at p
    exact p.trans take
  calc
    _ ≤ (d+1)*H*2^b*4^l*2^(d+l) := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) l)) small
    _ = (d+1)*2^(b+d)*(2^l)^2*(2^l*H) := by
      rw [pow_add, pow_add, show (4:ℕ) = 2^2 from rfl, ← pow_mul,
        Nat.mul_comm 2 l, pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 2)) take

end Direct.Budget
