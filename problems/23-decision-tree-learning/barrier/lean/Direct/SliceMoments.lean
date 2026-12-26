import Direct.SliceMasks

/-! Summing the contribution of every negative leaf to the coefficient systems. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {I J : Type} [DecidableEq I] {v : I → ℕ}
    {L : Finset J} {F : Finset (Finset I)} {k V : ℕ}
    {A : Finset I} {side : J → ℕ} {marks : J → Finset I}

def massAt (L : Finset J) (side : J → ℕ) (marks : J → Finset I) (s : Finset I) :=
  ∑ j ∈ L, if s ⊆ marks j then side j else 0

theorem collection (size : ∀ s ∈ F, s.card ≤ 3)
    (pri : ∀ i ∈ A, 2 ≤ v i) :
    (∑ s ∈ F, if s ⊆ A then ∏ i ∈ s, v i else 0) ≤ 8*∏ i ∈ A, v i := by
  refine le_trans ?_ (three_slots pri)
  unfold partialSum
  rw [← sum_filter, ← sum_filter]
  exact sum_le_sum_of_subset (fun s h =>
    mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp h).2,size _ (mem_filter.mp h).1⟩)

theorem weighted_sum (size : ∀ s ∈ F, s.card ≤ 3)
    (pri : ∀ j ∈ L, ∀ i ∈ marks j, 2 ≤ v i)
    (cap : (∑ j ∈ L, side j * ∏ i ∈ marks j, v i) ≤ 2*k*V) :
    (∑ s ∈ F, massAt L side marks s * ∏ i ∈ s, v i) ≤ 16*k*V := by
  unfold massAt
  simp only [sum_mul]
  rw [sum_comm]
  refine le_trans ?_ ((Nat.mul_le_mul_left 8 cap).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left (side j) (collection size (pri j hj)))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases e : s ⊆ marks j <;> simp [e]

end Direct.Slice
