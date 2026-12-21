import Direct.CompareLoss

/-! Choose the child with smaller error on the entire cell. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

theorem choose_child {D : Family I} {P : Pattern I} {i : I} {u v : DT I}
    (fresh : ∀ b, (i,b) ∉ P)
    (left : feasible D (insert (i,false) P) u)
    (right : feasible D (insert (i,true) P) v)
    (t : DT I) :
    2 * min (errors P t u) (errors P t v) ≤
      2 * errors P t (.ask i u v) + (active t i P).card := by
  have p := sum_le_sum (s := univ) (fun x _ => point_charge fresh left right t x)
  simp only [sum_add_distrib,spread,Equiv.sum_comp] at p
  unfold errors
  omega

omit [Fintype I] [DecidableEq I] in
theorem leaf_positive (t : DT I) : 0 < t.leaves := by
  induction t <;> simp only [Tree.leaves] <;> omega

def adequate (D : Family I) (K : ℕ) (P : Pattern I) : DT I → Prop
  | .leaf _ => True
  | .ask i l r =>
    (∀ b, (i,b) ∉ P) ∧ (D P ∨ (active (.ask i l r) i P).card ≤ K) ∧
      adequate D K (insert (i,false) P) l ∧ adequate D K (insert (i,true) P) r

end Direct.Compare
