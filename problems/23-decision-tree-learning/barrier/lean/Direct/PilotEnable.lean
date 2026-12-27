import Direct.PilotBranch

/-! The sensitive section of a large child has at most one pinned data input. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {f : (I → Bool) → Bool} {C : Finset I}
  {j : I} {x : I → Bool}

def pinned (f : (I → Bool) → Bool) (j i : I) (b : Bool) :=
  ∀ z, z i ≠ b → f z = f (Function.update z j false) ∧
    f z = f (Function.update z j true)

/-- A failed enabling condition makes the child irrelevant. At a word
where the child matters, every pinned data input must also matter. -/
theorem pin_visible {i : I}
    (p : pinned f j i (x i)) (free : i ∉ C) (out : j ∉ C)
    (active : f (Function.update x j false) ≠ f (Function.update x j true)) :
    sees f C x i := by
  let y := Function.update x i (!x i)
  have n : y i ≠ x i := by simp [y]
  have same := (p y n).1.symm.trans (p y n).2
  obtain ⟨b,h⟩ : ∃ b : Bool, f (Function.update x j b) ≠ f (Function.update y j b) := by
    by_contra! r
    exact active ((r false).trans (same.trans (r true).symm))
  refine ⟨Function.update x j b,Function.update y j b,?_,?_,h⟩
  · intro k m
    have s : k ≠ i := fun z => free (z ▸ m)
    have t : k ≠ j := fun z => out (z ▸ m)
    simp [y,Function.update_of_ne,s,t]
  intro k hk
  by_cases d : k = j
  · subst k
    simp
  simp [y,Function.update_of_ne,d,hk]

theorem only_one {S : Finset I} (ok : permits f C 2)
    (free : Disjoint S C) (out : j ∉ C) (side : j ∉ S)
    (active : f (Function.update x j false) ≠ f (Function.update x j true))
    (p : ∀ i ∈ S, pinned f j i (x i)) : S.card ≤ 1 := by
  have h := ok x (insert j S) (by
    intro i m
    rcases mem_insert.mp m with eq|a
    · subst i
      refine ⟨Function.update x j false,Function.update x j true,?_,?_,active⟩
      · intro k h
        have d : k ≠ j := fun z => out (z ▸ h)
        simp [Function.update_of_ne,d]
      intro k hk
      simp [Function.update_of_ne,hk]
    exact pin_visible (p i a) (fun r => disjoint_left.mp free a r) out active)
  rw [card_insert_of_not_mem side] at h
  omega

end Direct.Pilot
