import Direct.BudgetWeight

/-! The lower bound from sensitive coordinates on the all-one path. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I : Type} [DecidableEq I]

/-- Along an accepting path, every sensitive coordinate was tested.
This formulation avoids storing the whole list of questions. -/
theorem sensitive (t : Tree I) (w : I → ℕ) (x : I → Bool) (S : Finset I)
    (flip : ∀ i ∈ S, t.read (Function.update x i (!x i)) ≠ t.read x) :
    ∑ i ∈ S, w i ≤ t.depth w := by
  induction t generalizing S with
  | leaf b =>
    have e : S = ∅ := by
      exact Finset.eq_empty_of_forall_not_mem (fun i h => flip i h rfl)
    rw [e, sum_empty]
    exact Nat.zero_le _
  | ask j l r lo hi =>
    rw [Tree.depth]
    have cover : ∑ i ∈ S, w i ≤ w j + ∑ i ∈ S.erase j, w i := by
      by_cases m : j ∈ S
      · exact (add_sum_erase _ w m).symm.le
      · rw [erase_eq_of_not_mem m]
        omega
    apply cover.trans
    apply Nat.add_le_add_left
    by_cases h : x j = true
    · refine le_max_of_le_right (hi (S.erase j) ?_)
      intro i m
      obtain ⟨ne,e⟩ := mem_erase.mp m
      have g := flip i e
      simpa only [Tree.read, Function.update_of_ne ne.symm, h, if_true] using g
    · refine le_max_of_le_left (lo (S.erase j) ?_)
      intro i m
      obtain ⟨ne,e⟩ := mem_erase.mp m
      have g := flip i e
      simpa only [Tree.read, Function.update_of_ne ne.symm, h, if_false] using g

/-- For a genuine conjunction of individual requirements, the common
accepting input gives one more unit than the sum of mandatory fees. -/
theorem required (t : Tree I) (w : I → ℕ) (x : I → Bool) (S : Finset I)
    (neq : S.Nonempty)
    (flip : ∀ i ∈ S, t.read (Function.update x i (!x i)) ≠ t.read x) :
    1 + ∑ i ∈ S, w i ≤ t.weight w := by
  have a := sensitive t w x S flip
  have c := t.charged w
  have pos : 0 < t.weight w := by
    cases t with
    | leaf b =>
      obtain ⟨i,m⟩ := neq
      exact (flip i m rfl).elim
    | ask i l r =>
      rw [Tree.weight]
      have h := sides (l.weight w) (r.weight w)
      omega
  omega

end Direct.Budget
