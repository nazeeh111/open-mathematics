import Direct.AnchorResult

/-! Translate the learned tree to the original Boolean input without increasing depth. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt

variable {I : Type}

def reflect (a x : Input I) : Input I := fun i => if a i then !(x i) else x i

def relabel (a : Input I) : DT I → DT I
  | .leaf b => .leaf b
  | .ask i l r => orient i (a i) (relabel a l) (relabel a r)

theorem reflect_twice (a x : Input I) : reflect a (reflect a x) = x := by
  funext i
  cases e : a i <;> simp [reflect,e]

theorem relabel_run (a x : Input I) (t : DT I) :
    (relabel a t).run x = t.run (reflect a x) := by
  induction t with
  | leaf b => rfl
  | ask i l r hl hr =>
    rw [relabel,orient_run,hl,hr,UniformBarrier.Tree.run]
    cases e : a i <;> cases h : x i <;> simp [reflect,e,h]

theorem same_budget {t : DT I} {n : ℕ} (a : Input I) (h : within n t) :
    within n (relabel a t) := by
  induction t generalizing n with
  | leaf b => cases n <;> trivial
  | ask i l r hl hr =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [within] at h
      rw [relabel,orient]
      split
      · exact ⟨hr h.2,hl h.1⟩
      exact ⟨hl h.1,hr h.2⟩

variable [DecidableEq I] [Fintype I]

theorem flip_eq (a y : Input I) : flip a (full y) = reflect a y := by
  funext i
  cases e : a i <;> cases f : y i <;> simp [reflect,flip,full,e,f]

def risk (t u : DT I) : ℚ :=
  cnt (fun x => u.run x ≠ t.run x) / (trials I : ℚ)

def trained (K : Type) [Field K] (t : DT I) (d n : ℕ) (a : Input I) :=
  relabel a (compile K t d n a)

theorem train_depth (K : Type) [Field K] (t : DT I) (d n : ℕ) (a : Input I) :
    within n (trained K t d n a) :=
  same_budget a (is_tree K t d n a).2

theorem risk_count (K : Type) [Field K] (t : DT I) (d n m : ℕ) (a : Input I)
    (h : (start d (lifted K t a)).card ≤ m) :
    risk t (trained K t d n a) * trials I =
      cnt (fun y => missedBy K t d n m (a,y)) := by
  have pos : 0 < trials I := Fintype.card_pos
  rw [risk,div_mul_cancel₀ _ (by positivity)]
  unfold cnt
  let eqv : Input I ≃ Input I := ⟨reflect a,reflect a,reflect_twice a,reflect_twice a⟩
  symm
  apply Fintype.sum_equiv eqv
  intro y
  have q : eqv y = reflect a y := rfl
  simp [q,trained,relabel_run,reflect_twice,missedBy,h,flip_eq]

end Hunt

end Direct.Anchor
