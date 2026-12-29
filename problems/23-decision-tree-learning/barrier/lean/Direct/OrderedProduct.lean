import Direct.OrderedBoxes

/-!
# An interleaving lower bound

Fix the initial maximum R throughout the induction. After splitting
one slot, all prices remain at most R. If a different expensive slot
is present then the induction applies to each branch with the same R.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Ordered
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Boxes I J} {R : ℕ} {t : Tree (I × J)}

theorem interleaving (ok : t.separates A) (cap : ∀ i, (A i).price ≤ R)
    (costly : ∃ i, 1 < (A i).price) : volume A ≤ R * t.cherries := by
  induction t generalizing A with
  | leaf ans =>
    by_cases dead : ∃ i, (A i).price = 0
    · obtain ⟨i,zero⟩ := dead
      exact (free_slot zero).le.trans (Nat.zero_le _)
    · exact (active (not_exists.mp dead) costly ans ok).elim
  | node p l r hl hr =>
    rw [Tree.cherries]
    by_cases more : ∃ i, i ≠ p.1 ∧ 1 < (A i).price
    · obtain ⟨i,diff,hi⟩ := more
      have small (b : Prop) (k : I) : (limit A p b k).price ≤ R :=
        (limit_cost A p b k).trans (cap k)
      have keep (b : Prop) : ∃ k, 1 < (limit A p b k).price := by
        refine ⟨i,?_⟩
        simpa [limit,diff] using hi
      have lo : l.separates (limit A p False) := by simpa using subproblem ok False
      have up : r.separates (limit A p True) := by simpa using subproblem ok True
      refine (subadditive A p).trans ?_
      refine (add_le_add (hl lo (small _) (keep _)) (hr up (small _) (keep _))).trans ?_
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (le_max_right _ _)
    · by_cases dead : ∃ i, (A i).price = 0
      · obtain ⟨i,zero⟩ := dead
        exact (free_slot zero).le.trans (Nat.zero_le _)
      · have last : volume A ≤ R := one_left (j := p.1) cap (not_exists.mp dead)
          (fun i ne h => more ⟨i,ne,h⟩)
        exact last.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem product (ok : t.separates A) (pos : 1 ≤ R) (cap : ∀ i, (A i).price ≤ R) :
    volume A ≤ R * max 1 t.cherries := by
  by_cases large : ∃ i, 1 < (A i).price
  · exact (interleaving ok cap large).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  by_cases dead : ∃ i, (A i).price = 0
  · obtain ⟨i,zero⟩ := dead
    exact (free_slot zero).le.trans (Nat.zero_le _)
  have unit : volume A = 1 := by
    refine prod_eq_one (fun i _ => ?_)
    have l := not_exists.mp large i
    have nz := not_exists.mp dead i
    omega
  exact unit.le.trans (pos.trans (Nat.le_mul_of_pos_right _ (by omega)))

end Direct.Ordered
