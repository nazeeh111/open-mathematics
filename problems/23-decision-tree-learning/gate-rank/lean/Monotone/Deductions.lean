import Monotone.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The weighted hitting certificate, including zero deductions. -/
namespace CubeTree.Deductions
open Finset
variable {I T : Type} [DecidableEq I]

def load (steps : Finset T) (E : T → Finset I) (y : T → ℕ) (i : I) :=
  ∑ t ∈ steps, if i ∈ E t then y t else 0

theorem double_count (steps : Finset T) (E : T → Finset I) (y : T → ℕ)
    (U : Finset I) :
    (∑ i ∈ U, load steps E y i) = ∑ t ∈ steps, (U ∩ E t).card * y t := by
  unfold load
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have filt : U.filter (fun i => i ∈ E t) = U ∩ E t := by
    ext i; simp
  rw [← sum_filter, filt, sum_const, Nat.nsmul_eq_mul]

theorem hit_price (steps : Finset T) (E : T → Finset I) (y : T → ℕ)
    (D U : Finset I) (w : I → ℕ) (r : ℕ)
    (small : ∀ t ∈ steps, (E t).card ≤ r)
    (pays : ∀ t ∈ steps, ∃ i ∈ D, i ∈ E t)
    (feasible : ∀ i ∈ D, load steps E y i ≤ w i)
    (tight : ∀ i ∈ U, load steps E y i = w i) :
    (∑ i ∈ U, w i) ≤ r * ∑ i ∈ D, w i := by
  have dual : (∑ t ∈ steps, y t) ≤ ∑ i ∈ D, w i := by
    refine le_trans ?_ (sum_le_sum feasible)
    rw [double_count]
    apply sum_le_sum
    intro t ht
    obtain ⟨i,hi,edge⟩ := pays t ht
    have nonempty : 0 < (D ∩ E t).card :=
      card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,edge⟩⟩
    exact Nat.le_mul_of_pos_left _ nonempty
  calc
    _ = ∑ i ∈ U, load steps E y i := (sum_congr rfl tight).symm
    _ = _ := double_count steps E y U
    _ ≤ r * ∑ t ∈ steps, y t := by
      rw [mul_sum]
      exact sum_le_sum fun t ht =>
        Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (small t ht))
    _ ≤ _ := Nat.mul_le_mul_left _ dual

/-- A step reduces every position in the selected support by the same
amount and leaves a selected minimizer tight. No strict positivity
hypothesis on the minimum is needed. -/
theorem deduct (w z : I → ℕ) (A : Finset I) (j : I)
    (within : ∀ i, z i ≤ w i) (chosen : j ∈ A)
    (least : ∀ i ∈ A, w j - z j ≤ w i - z i) :
    let next := fun i => z i + if i ∈ A then w j - z j else 0
    (∀ i, next i ≤ w i) ∧ next j = w j ∧
      (∀ i, z i = w i → next i = w i) := by
  dsimp only
  have ok (i : I) : z i + (if i ∈ A then w j - z j else 0) ≤ w i := by
    by_cases h : i ∈ A
    · rw [if_pos h]
      have a := least i h
      have b := within i
      omega
    · rw [if_neg h, Nat.add_zero]
      exact within i
  refine ⟨ok,?_,?_⟩
  · rw [if_pos chosen]
    have b := within j
    omega
  · intro i h
    exact le_antisymm (ok i) (by rw [h]; exact Nat.le_add_right _ _)

end CubeTree.Deductions
