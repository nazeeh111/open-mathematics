import Monotone.Leader
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Selector counting on a fixed outside assignment. The set of marks
missed by the adaptive path need not be known before the first test. -/
namespace CubeTree.Selector
open Tree Finset

variable {I V A : Type} [DecidableEq I] [Fintype I]

/-- V indexes raw bits, and I indexes the blocks on which the mark is
not queried. The common agreement word is obtained by zeroing those
blocks. A witnessing row is chosen once per leaf. -/
theorem missed (t : Tree V) (word : (I → A) → V → Bool) (empty : V → Bool)
    (event : Finset (I → A)) (fiber : ℕ → I → Finset A)
    (miss : ∀ x ∈ event, ∀ i, t.reads (word x) i → word x i = empty i)
    (allowed : ∀ x ∈ event, ∀ i, x i ∈ fiber (t.address (word x)) i)
    (r : I → ℕ)
    (bounded : ∀ l, ∀ i, (fiber l i).card ≤ r i) :
    event.card ≤ ∏ i, r i := by
  let B := fiber (t.address empty)
  have contain : event ⊆ Fintype.piFinset B := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have same := t.path_of_agreement _ _ (miss x hx)
    simpa only [B,same] using allowed x hx i
  refine (card_le_card contain).trans ?_
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod' (fun i _ => bounded _ i)

variable {D : Type} [DecidableEq A]

/-- A fixed collection of witnessed labels. Charging the largest fiber
by all ordered pairs costs only the collision budget plus the diagonal. -/
theorem large_fibers (W : Finset A) (S : Finset D) (B : D → Finset A)
    (sub : ∀ j ∈ S, B j ⊆ W) (h : ℕ)
    (collision : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      (S.filter (fun j => a ∈ B j ∧ b ∈ B j)).card ≤ h) :
    ∑ j ∈ S, (B j).card^2 ≤ W.card * (W.card*h + S.card) := by
  let test := fun a b j => if a ∈ B j ∧ b ∈ B j then 1 else (0:ℕ)
  have row (j : D) (hj : j ∈ S) :
      (B j).card^2 = ∑ a ∈ W, ∑ b ∈ W, test a b j := by
    have k : W.filter (fun a => a ∈ B j) = B j := by
      ext a
      simp only [mem_filter, and_iff_right_of_imp (fun h => sub j hj h)]
    have first (a : A) : ∑ b ∈ W, test a b j =
        if a ∈ B j then (B j).card else 0 := by
      by_cases g : a ∈ B j
      · simp only [test,g,true_and,if_true,← sum_filter,k]
        simp
      · simp [test,g]
    simp_rw [first]
    rw [← sum_filter,k]
    simp [pow_two]
  have limit (a : A) (ha : a ∈ W) :
      ∑ b ∈ W, ∑ j ∈ S, test a b j ≤ W.card*h + S.card := by
    calc
      _ ≤ ∑ b ∈ W, (h + if b = a then S.card else 0) := by
        apply sum_le_sum
        intro b hb
        simp only [test,← sum_filter,sum_const]
        simp
        by_cases eq : b = a
        · rw [if_pos eq]
          exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
        · rw [if_neg eq,add_zero]
          exact collision a ha b hb (Ne.symm eq)
      _ = _ := by simp [sum_add_distrib,ha]
  calc
    _ = ∑ j ∈ S, ∑ a ∈ W, ∑ b ∈ W, test a b j :=
      sum_congr rfl row
    _ = ∑ a ∈ W, ∑ b ∈ W, ∑ j ∈ S, test a b j := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _a ∈ W, (W.card*h + S.card) := sum_le_sum limit
    _ = _ := by simp

end CubeTree.Selector
