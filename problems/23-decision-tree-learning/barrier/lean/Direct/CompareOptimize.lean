import Direct.CompareFit

/-! The recurrence respects the leaf budget and minimizes the finite loss. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

theorem admissible (D : Family I) (w : Weights I) (P : Pattern I)
    (b d : ℕ) (pos : 0 < b) (le : b ≤ d) :
    feasible D P (solve D w d P b) ∧ (solve D w d P b).leaves ≤ b := by
  induction d generalizing P b with
  | zero => omega
  | succ d ih =>
    have h := (step D w d P b).1
    generalize solve D w (d+1) P b = t at h ⊢
    unfold options at h
    rw [mem_insert,mem_insert] at h
    rcases h with rfl|rfl|h
    · exact ⟨trivial,pos⟩
    · exact ⟨trivial,pos⟩
    obtain ⟨⟨i,a⟩,v,rfl⟩ := mem_image.mp h
    obtain ⟨u,ok,fr,p⟩ := mem_filter.mp v
    have lt : a < b := mem_range.mp (mem_product.mp u).2
    obtain ⟨left,l⟩ := ih (insert (i,false) P) a p (by omega)
    obtain ⟨right,r⟩ := ih (insert (i,true) P) (b-a) (by omega) (by omega)
    simp only [fork,feasible,Tree.leaves]
    exact ⟨⟨ok,fr,left,right⟩,by omega⟩

theorem optimal_fit (D : Family I) (w : Weights I) (P : Pattern I)
    (b d : ℕ) (t : DT I) (ok : feasible D P t) (cap : t.leaves ≤ b)
    (le : b ≤ d) : value w P (solve D w d P b) ≤ value w P t := by
  induction d generalizing P b t with
  | zero =>
    have := leaf_positive t
    omega
  | succ d ih =>
    have win := (step D w d P b).2
    cases t with
    | leaf x => exact win _ (leaf_option _ _ _ _ x)
    | ask i l r =>
      rw [feasible] at ok
      rw [Tree.leaves] at cap
      have a := leaf_positive l
      have m := leaf_positive r
      refine le_trans (win _ (fork_option _ _ _ _ i ok.1 ok.2.1 l.leaves a (by omega))) ?_
      unfold fork
      rw [value,value]
      exact Nat.add_le_add
        (ih _ l.leaves l ok.2.2.1 le_rfl (by omega))
        (ih _ (b-l.leaves) r ok.2.2.2 (by omega) (by omega))

end Direct.Compare
