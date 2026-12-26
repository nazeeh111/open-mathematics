import Direct.BudgetPrune
import Direct.BudgetPairs

/-! Every order pays for both heavy inputs and remaining pairs at a complete node. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- A conjunction with disjoint two-bit disjunctions. A pair costs
one even when its two input bits have external price zero. -/
theorem pair_weight (w : I → ℕ) (S : Finset I) (T : Finset J)
    (t : Tree (Pos I J)) (h : ∀ x, t.read x = true ↔ goals S T x) :
    (∑ i ∈ S, w i) + T.card ≤ t.weight (pays w) := by
  suffices ∀ (n : ℕ) (A : Finset I) (B : Finset J) (u : Tree (Pos I J)),
      u.volume ≤ n → (∀ x, u.read x = true ↔ goals A B x) →
      (∑ i ∈ A, w i) + B.card ≤ u.weight (pays w) from
    this t.volume S T t le_rfl h
  intro n
  induction n with
  | zero =>
    intro A B u a
    have := volume_pos u
    omega
  | succ n ih =>
    intro A B u bound eval
    cases u with
    | leaf d =>
      obtain ⟨rfl,rfl⟩ := goals_leaf d A B eval
      simp
    | ask i l r =>
      rw [Tree.volume] at bound
      have ll : l.volume ≤ n := by have := volume_pos r; omega
      have lr : r.volume ≤ n := by have := volume_pos l; omega
      rw [Tree.weight]
      have child := sides (l.weight (pays w)) (r.weight (pays w))
      cases i with
      | inl j =>
        have high := ih (A.erase j) B (r.fix (.inl j) true)
          ((fix_volume _ _ _).trans lr) (by
            intro x
            rw [Tree.fix_read,pin,← single_off x A B j]
            have e := eval (Function.update x (.inl j) true)
            rw [Tree.read,Function.update_self,if_pos (rfl : true = true)] at e
            exact e)
        have m := fix_weight r (pays w) (.inl j) true
        have s : (∑ i ∈ A, w i) ≤ w j + ∑ i ∈ A.erase j, w i := by
          by_cases g : j ∈ A
          · exact (add_sum_erase _ w g).symm.le
          rw [erase_eq_of_not_mem g]
          omega
        rw [pays]
        omega
      | inr p =>
        obtain ⟨j,b⟩ := p
        have low := ih A (B.erase j) ((l.fix (.inr (j,b)) false).fix (.inr (j,!b)) true)
          ((fix_volume _ _ _).trans ((fix_volume _ _ _).trans ll)) (by
            intro x
            rw [Tree.fix_read,pin,Tree.fix_read,pin,← pair_off x A B j b false]
            have e := eval (pin_pair x j b false)
            unfold pin_pair at e
            rw [Tree.read,Function.update_self,if_neg Bool.false_ne_true] at e
            exact e)
        have high := ih A (B.erase j) ((r.fix (.inr (j,b)) true).fix (.inr (j,!b)) true)
          ((fix_volume _ _ _).trans ((fix_volume _ _ _).trans lr)) (by
            intro x
            rw [Tree.fix_read,pin,Tree.fix_read,pin,← pair_off x A B j b true]
            have e := eval (pin_pair x j b true)
            unfold pin_pair at e
            rw [Tree.read,Function.update_self,if_pos (rfl : true = true)] at e
            exact e)
        have p := low.trans ((fix_weight _ _ _ _).trans (fix_weight _ _ _ _))
        have q := high.trans ((fix_weight _ _ _ _).trans (fix_weight _ _ _ _))
        have e : B.card ≤ (B.erase j).card + 1 := by
          by_cases a : j ∈ B
          · have := card_erase_add_one a
            omega
          rw [erase_eq_of_not_mem a]
          omega
        omega

end Direct.Budget
