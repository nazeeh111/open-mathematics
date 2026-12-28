import Direct.SixTree

/-! Statements of the optimum-cost separation with explicit witnesses. -/

namespace Direct.Six
open Finset
noncomputable section
set_option maxHeartbeats 800000

theorem optima {p : ℝ} (pos : 0 < p) (one : p < 1) :
    Monotone gate ∧ Partition cells ∧ witness.valid ∅ univ = true ∧
    cost p cells = optimum p ∧
    cost p (witness.parts ∅ univ) = optimum p + (p*(1-p))^2 ∧
    (∀ L, Partition L → cost p cells ≤ cost p L) ∧
    (∀ t : Tree, t.valid ∅ univ = true →
      cost p (witness.parts ∅ univ) ≤ cost p (t.parts ∅ univ)) := by
  refine ⟨increasing,partition,valid_tree,cells_cost p,tree_cost p,?_,?_⟩
  · intro L h
    rw [cells_cost]
    exact partition_bound pos one h
  intro t ok
  rw [tree_cost]
  exact tree_bound pos one ok

theorem separation {p : ℝ} (pos : 0 < p) (one : p < 1)
    (t : Tree) (ok : t.valid ∅ univ = true) :
    cost p cells < cost p (t.parts ∅ univ) := by
  rw [cells_cost]
  exact lt_of_lt_of_le (lt_add_of_pos_right _
    (pow_pos (mul_pos pos (sub_pos.mpr one)) 2)) (tree_bound pos one ok)

theorem uniform : cost (1/2) cells = 33/8 ∧
    cost (1/2) (witness.parts ∅ univ) = 67/16 ∧
    (∀ L, Partition L → 33/8 ≤ cost (1/2) L) ∧
    (∀ t : Tree, t.valid ∅ univ = true → 67/16 ≤ cost (1/2) (t.parts ∅ univ)) := by
  obtain ⟨_,_,_,e,d,h,k⟩ := optima (p:=1/2) (by norm_num) (by norm_num)
  norm_num [optimum] at e d
  rw [e] at h
  rw [d] at k
  exact ⟨e,d,h,k⟩

end
end Direct.Six
