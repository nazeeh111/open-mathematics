import Direct.TollOuter

/-! Products on all subsets of at most three queried marks. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {I : Type} [DecidableEq I] {v : I → ℕ} {A : Finset I}
    {i : I} {r : ℕ}

/-- Only keep marked subsets of size at most r. -/
def partialSum (v : I → ℕ) (r : ℕ) (A : Finset I) :=
  ∑ s ∈ A.powerset, if s.card ≤ r then ∏ j ∈ s, v j else 0

theorem insert_slot (e : i ∉ A) (r : ℕ) :
    partialSum v (r+1) (insert i A) =
       partialSum v (r+1) A + v i * partialSum v r A := by
  unfold partialSum
  rw [sum_powerset_insert e, mul_sum]
  congr 1
  refine sum_congr rfl fun s m => ?_
  have h : i ∉ s := fun b => e (mem_powerset.mp m b)
  rw [prod_insert h, card_insert_of_not_mem h]
  by_cases z : s.card ≤ r
  · rw [if_pos z,if_pos (Nat.add_le_add_right z 1)]
  · rw [if_neg z, if_neg (by omega), mul_zero]

omit [DecidableEq I] in
theorem partial_zero (v : I → ℕ) (A : Finset I) :
    partialSum v 0 A = 1 := by
  classical
  rw [partialSum, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  intro s _ n
  have h : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
  exact if_neg (not_le_of_gt h)

theorem partial_bound (h : ∀ j ∈ A, 2 ≤ v j) :
    ∀ r, partialSum v r A ≤ 2^r * ∏ i ∈ A, v i := by
  induction A using Finset.induction_on with
  | empty =>
    intro r
    simpa [partialSum] using (show 1 ≤ 2^r from Nat.pow_pos (by decide : 0 < 2))
  | @insert i a m ih =>
    have b : 2 ≤ v i := h _ (mem_insert_self ..)
    have e := ih (fun j hj => h _ (mem_insert_of_mem hj))
    intro r
    cases r with
    | zero =>
      rw [partial_zero, pow_zero, one_mul, prod_insert m]
      have g := e 0
      rw [partial_zero, pow_zero, one_mul] at g
      exact Nat.mul_pos (by omega : 0 < v i) g
    | succ r =>
      rw [insert_slot m, prod_insert m]
      refine (Nat.add_le_add (e (r+1)) (Nat.mul_le_mul_left _ (e r))).trans ?_
      rw [pow_succ]
      have u := Nat.mul_le_mul_right (2^r * ∏ j ∈ a, v j) b
      nlinarith only [u]

theorem three_slots (h : ∀ j ∈ A, 2 ≤ v j) :
    partialSum v 3 A ≤ 8 * ∏ i ∈ A, v i :=
  partial_bound h 3

end Direct.Slice
