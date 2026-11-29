import Acceptance

namespace Tangrams

def Admits (q : Nat) : Prop := ∃ word : Nat → Fin q, InfiniteAvoids word 5

theorem least_of_upper (upper : Admits 5) : Admits 5 ∧ ∀ q, Admits q → 5 ≤ q := by
  refine ⟨upper, ?_⟩
  intro q ⟨w, safe⟩
  apply Classical.byContradiction
  intro small
  let symbol := fun i => if h : i < q then (⟨i,h⟩ : Fin q) else w 0
  have covers : ∀ x : Fin q, x = symbol 0 ∨ x = symbol 1 ∨ x = symbol 2 ∨ x = symbol 3 := by
    intro x
    have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
    rcases hx with h|h|h|h
    · left; apply Fin.ext; simp [symbol, ← h, x.isLt]
    · right; left; apply Fin.ext; simp [symbol, ← h, x.isLt]
    · right; right; left; apply Fin.ext; simp [symbol, ← h, x.isLt]
    · right; right; right; apply Fin.ext; simp [symbol, ← h, x.isLt]
  exact node_0 _ _ _ _ covers (Prefix w 32) (by simp [Prefix]) (safe 32)

#print axioms least_of_upper
end Tangrams
