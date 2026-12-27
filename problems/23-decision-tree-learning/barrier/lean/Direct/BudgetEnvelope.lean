import Direct.BudgetTree

/-! Remote coordinates inside a true module cannot be lost at a total observed child. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {X : Type}
abbrev Bitfun (X : Type) := (X → Bool) → Bool

def reads (S : Finset X) (g : Bitfun X) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y

def uses (i : X) (g : Bitfun X) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ g x ≠ g y

def active (g : Bitfun X) : Prop :=
  ∃ x y, g x ≠ g y

def Determines (D : Finset X) (g : Bitfun X) : Prop :=
  reads D g ∧ ∀ i ∈ D, uses i g

variable [DecidableEq X]

def restrictTo (f : Bitfun X) (D : Finset X) (z : X → Bool) : Bitfun X :=
  fun x => f fun i => if i ∈ D then x i else z i

def IsBlock (f : Bitfun X) (D : Finset X) (g : Bitfun X) : Prop :=
  Determines D g ∧ active g ∧ ∀ z, active (restrictTo f D z) → restrictTo f D z = g

/-- Lower and upper bounds coincide on a section while unmentioned bits
are still free. All essential variables of the active block are retained. -/
theorem retains {D S : Finset X} {f lo hi g u : Bitfun X} {z : X → Bool}
    (block : IsBlock f D g) (lower : ∀ y, lo y ≤ f y) (upper : ∀ y, f y ≤ hi y)
    (low : restrictTo lo D z = u) (high : restrictTo hi D z = u)
    (act : active u) (ue : reads S u) : D ⊆ S ∧ g = u := by
  have eq : restrictTo f D z = u := by
    funext x
    have p : restrictTo lo D z x ≤ restrictTo f D z x := lower _
    have q : restrictTo f D z x ≤ restrictTo hi D z x := upper _
    rw [low] at p
    rw [high] at q
    exact le_antisymm q p
  have e : g = u := (block.2.2 z (by rwa [eq])).symm.trans eq
  refine ⟨?_,e⟩
  intro i hi
  by_contra miss
  obtain ⟨x,y,h,d⟩ := block.1.2 i hi
  apply d
  rw [e]
  exact ue x y (fun j hj => h j (by rintro rfl; exact miss hj))

theorem restrict_twice (f : Bitfun X) {D S : Finset X} (h : S ⊆ D)
    (x y : X → Bool) :
    restrictTo (restrictTo f D x) S y =
      restrictTo f S (fun i => if i ∈ D then y i else x i) := by
  funext z
  apply congrArg f
  funext i
  by_cases e : i ∈ S
  · simp [e, h e]
  simp [e]

theorem active_outer (f : Bitfun X) {D S : Finset X} (x y : X → Bool)
    (a : active (restrictTo (restrictTo f D x) S y)) :
    active (restrictTo f D x) := by
  obtain ⟨p,q,e⟩ := a
  exact ⟨(fun i => if i ∈ S then p i else y i),
    (fun i => if i ∈ S then q i else y i),e⟩

theorem block_trans {f g j : Bitfun X} {D S : Finset X}
    (outer : IsBlock f D g) (inner : IsBlock g S j) (sub : S ⊆ D) :
    IsBlock f S j := by
  refine ⟨inner.1,inner.2.1,?_⟩
  intro z h
  have link : restrictTo (restrictTo f D z) S z = restrictTo f S z := by
    rw [restrict_twice f sub]
    simp
  have q := active_outer f (D := D) (S := S) z z (by rwa [link])
  rw [outer.2.2 z q] at link
  exact link.symm.trans (inner.2.2 z (by rwa [link]))

end Direct.Budget
