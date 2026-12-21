import Direct.FanPath

/-! Evaluation, discount cost, locality and disjointness for continuation trees. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}

/-- Evaluate t before continuing with l or r according to its answer. -/
def branch (l r : DT I) : DT I → DT I
  | .leaf b => if b then r else l
  | .ask i u v => .ask i (branch l r u) (branch l r v)

theorem apply_branch (l r t : DT I) (x : Input I) :
    (branch l r t).run x = if t.run x then r.run x else l.run x := by
  induction t with
  | leaf b => cases b <;> rfl
  | ask i u v hl hr =>
    cases e : x i <;> simp [branch,UniformBarrier.Tree.run,e,hl,hr]

theorem cost_branch (l r t : DT I) (high x : Input I) :
    count high x (branch l r t) =
    count high x t + if t.run x then count high x r else count high x l := by
  induction t with
  | leaf b => cases b <;> simp [count,branch,UniformBarrier.Tree.run]
  | ask i u v hl hr =>
    cases e : x i <;> simp [branch,UniformBarrier.Tree.run,count,e,hl,hr,Nat.add_assoc]

theorem interp_branch (l r t : DT I) (x : Point I) :
    interp x (branch l r t) =
    (1-interp x t)*interp x l + interp x t*interp x r := by
  induction t with
  | leaf b => cases b <;> simp [branch,interp,digit]
  | ask i u v hl hr =>
    rw [branch,interp,interp,hl,hr]
    ring

variable [DecidableEq I]

theorem branch_area (l r t : DT I) :
    area (branch l r t) ⊆ area t ∪ area l ∪ area r := by
  induction t with
  | leaf b => cases b <;> simp [branch,area]
  | ask i u v hl hr =>
    intro j hj
    simp only [branch,area,mem_insert,mem_union] at hj ⊢
    rcases hj with same|left|right
    · exact .inl (.inl (.inl same))
    · have x := hl left
      simp only [mem_union] at x
      tauto
    have y := hr right
    simp only [mem_union] at y
    tauto

theorem fresh_branch {l r t : DT I} (ht : fresh t) (hl : fresh l) (hr : fresh r)
    (left : Disjoint (area t) (area l)) (right : Disjoint (area t) (area r)) :
    fresh (branch l r t) := by
  induction t with
  | leaf b => cases b <;> assumption
  | ask i u v hu hv =>
    rw [fresh] at ht
    rw [area,disjoint_insert_left,disjoint_union_left] at left right
    have a (w : DT I) (no : avoids i w) : avoids i (branch l r w) := by
      rw [← outside] at no ⊢
      intro x
      have inc := branch_area l r w x
      simp only [mem_union] at inc
      exact inc.elim (fun h => h.elim no left.1) right.1
    exact ⟨a _ ht.1,a _ ht.2.1,hu ht.2.2.1 left.2.1 right.2.1,
      hv ht.2.2.2 left.2.2 right.2.2⟩

end Direct.Fan
