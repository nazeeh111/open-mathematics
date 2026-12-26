import Direct.BudgetTree

/-! The same projection will bound the weighted rank, including the last join. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I : Type}

theorem combine_mono {a b c d : ℕ} (x : a ≤ c) (y : b ≤ d) :
    combine a b ≤ combine c d := by
  unfold combine
  split_ifs <;> omega

theorem combine_add (a b k : ℕ) :
    combine (a+k) (b+k) = combine a b + k := by
  unfold combine
  split_ifs <;> omega

def Tree.weight (w : I → ℕ) : Tree I → ℕ
  | .leaf _ => 0
  | .ask i l r => w i + combine (l.weight w) (r.weight w)

theorem Tree.weight_mono (t : Tree I) {w v : I → ℕ}
    (e : t.only fun i => w i ≤ v i) : t.weight w ≤ t.weight v := by
  induction t with
  | leaf => exact le_rfl
  | ask i l r x y =>
    rw [Tree.only] at e
    rw [Tree.weight, Tree.weight]
    exact Nat.add_le_add e.1 (combine_mono (x e.2.1) (y e.2.2))

theorem Tree.weight_raise (t : Tree I) (fr : t.fresh) (i : I)
    {w v : I → ℕ} {d : ℕ} (cost : w i ≤ v i + d)
    (other : ∀ j, j ≠ i → w j ≤ v j) : t.weight w ≤ t.weight v + d := by
  induction t with
  | leaf => simp [Tree.weight]
  | ask j l r x y =>
    rw [Tree.fresh] at fr
    rw [Tree.weight, Tree.weight]
    by_cases h : j = i
    · subst j
      have p : l.weight w ≤ l.weight v := l.weight_mono (l.only_mono fr.2.2.1 other)
      have q : r.weight w ≤ r.weight v := r.weight_mono (r.only_mono fr.2.2.2 other)
      have := combine_mono p q
      omega
    · have p := combine_mono (x fr.1) (y fr.2.1)
      rw [combine_add] at p
      have a := other _ h
      omega

theorem Tree.charged (t : Tree I) (w : I → ℕ) :
    t.depth w ≤ t.weight w - 1 := by
  induction t with
  | leaf => simp [Tree.depth]
  | ask i l r x y =>
    rw [Tree.depth, Tree.weight]
    have h := sides (l.weight w) (r.weight w)
    omega

end Direct.Budget
