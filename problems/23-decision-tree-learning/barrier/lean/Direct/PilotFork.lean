import Direct.PilotFront

/-! Where two simulations can first disagree. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Test

variable {X : Type} [DecidableEq X] {i j : X} {K x y : X → Bool} {t : Test X}

/-- Before two deterministic runs disagree on i or j they must have
reached the same first one of these questions. -/
theorem fork (a : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (b : i ∈ t.front K x) (c : j ∈ t.front K y) :
    j ∈ t.front K x ∨ i ∈ t.front K y := by
  induction t with
  | stop _ => simp [front] at b
  | ask k p u ih =>
    cases h : K k with
    | false => simp [front,h] at b
    | true =>
      simp only [front,if_pos h,mem_insert] at b c ⊢
      by_cases e : k = i
      · exact Or.inr (Or.inl e.symm)
      by_cases d : k = j
      · exact Or.inl (Or.inl d.symm)
      rw [← a k e d] at c ⊢
      exact (ih (x k) (b.resolve_left (Ne.symm e)) (c.resolve_left (Ne.symm d))).imp
        Or.inr Or.inr

/-- Equality on known answers except at an untouched coordinate suffices. -/
theorem replay (h : ∀ k, K k = true → k ≠ i → x k = y k)
    (m : i ∉ t.front K x) : ∀ k ∈ t.front K x, x k = y k :=
  fun k p => h k (known K t x k p) (by rintro rfl; exact m p)

/-- Pivotality at a full assignment. -/
def pivot (t : Test X) (x : X → Bool) (i : X) : Prop :=
  ∃ y, t.run x ≠ t.run y ∧ ∀ j, j ≠ i → x j = y j

theorem paid_for (h : t.pivot x i) : i ∈ t.seen x := by
  obtain ⟨_,s,a⟩ := h
  exact forced s a

end Test

end Direct.Pilot
