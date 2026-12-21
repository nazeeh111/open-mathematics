import Direct.CompareAverage

/-! Pruning all weak positions into a downward-closed family of permitted prefixes. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Find an admissible tree with no increase in leaf budget. If every
unsupported test is pivotal on at most K inputs in its original cell,
the new tree costs at most (leaves - 1) K / 2 mistakes. -/
theorem prune_to {D : Family I} (down : downward D)
    {K : ℕ} {P : Pattern I} (t : DT I) (ready : adequate D K P t) :
    ∃ u : DT I, feasible D P u ∧ u.leaves ≤ t.leaves ∧
      2 * errors P t u + K ≤ t.leaves * K := by
  induction t generalizing P with
  | leaf b =>
    exact ⟨.leaf b,trivial,le_refl _,by simp [errors,mistake,Tree.leaves]⟩
  | ask i l r hl hr =>
    rw [adequate] at ready
    obtain ⟨fresh,here,a,b⟩ := ready
    obtain ⟨u,fu,lu,eu⟩ := hl a
    obtain ⟨v,fv,lv,ev⟩ := hr b
    rw [Tree.leaves,Nat.add_mul]
    rcases here with ok|tiny
    · refine ⟨.ask i u v,?_,?_,?_⟩
      · rw [feasible]
        exact ⟨ok,fresh,fu,fv⟩
      · rw [Tree.leaves]
        exact Nat.add_le_add lu lv
      rw [pay_split]
      omega
    have ch := choose_child fresh fu fv (.ask i l r)
    rw [pay_split] at ch
    rcases le_total (errors P (.ask i l r) u) (errors P (.ask i l r) v) with a|b
    · rw [min_eq_left a] at ch
      exact ⟨u,weaken down u (subset_insert _ _) fu,by omega,by omega⟩
    rw [min_eq_right b] at ch
    exact ⟨v,weaken down v (subset_insert _ _) fv,by omega,by omega⟩

end Direct.Compare
