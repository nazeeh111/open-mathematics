import Direct.OrderedBoundary

/-!
# The least number of accepting leaves for a two-set promise

All point sets on the local block are permitted. A restriction only
removes constraints. It neither changes the coordinate domain nor
charges for answers supplied by the restriction.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Ordered
variable {J : Type}

namespace Tree

def accepted : Tree J → ℕ
  | .leaf b => if b then 1 else 0
  | .node _ l r => l.accepted + r.accepted

def cherries : Tree J → ℕ
  | .leaf _ => 0
  | .node _ l r => max 1 (l.cherries + r.cherries)

theorem yes_leaf {t : Tree J} {x : Finset J} (h : t.read x) : 1 ≤ t.accepted := by
  induction t with
  | leaf b =>
    change b at h
    simp [accepted,h]
  | node j l r hl hr =>
    rw [read] at h
    rw [accepted]
    split at h
    · exact (hr h).trans (Nat.le_add_left _ _)
    · exact (hl h).trans (Nat.le_add_right _ _)

theorem tabulate (S : Finset J) (f : Finset J → Prop) :
    ∃ t : Tree J, ∀ x, t.read x ↔ f (x ∩ S) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨.leaf (f ∅),fun x => ?_⟩
    simp [read]
  | @insert i S _ ih =>
    obtain ⟨u,lo⟩ := ih f
    obtain ⟨v,hi⟩ := ih (fun z => f (insert i z))
    refine ⟨.node i u v,fun x => ?_⟩
    by_cases h : i ∈ x
    · have e : x ∩ insert i S = insert i (x ∩ S) := by
        ext j
        by_cases ji : j = i <;> simp [ji,h]
      simpa [read,h,e] using hi x
    · have e : x ∩ insert i S = x ∩ S := by
        ext j
        by_cases ji : j = i <;> simp [ji,h]
      simpa [read,h,e] using lo x
end Tree

structure Task (J : Type) where
  up : Finset J → Prop
  down : Finset J → Prop
  apart : ∀ x, up x → ¬ down x

namespace Task

def fits (A : Task J) (t : Tree J) : Prop :=
  (∀ x, A.up x → t.read x) ∧ (∀ x, A.down x → ¬ t.read x)

def pin (A : Task J) (j : J) (b : Prop) : Task J where
  up x := A.up x ∧ (j ∈ x ↔ b)
  down x := A.down x ∧ (j ∈ x ↔ b)
  apart x h d := A.apart x h.1 d.1

variable [Fintype J]

theorem possible (A : Task J) :
    ∃ n, ∃ t, A.fits t ∧ t.accepted = n := by
  obtain ⟨t,good⟩ := Tree.tabulate univ A.up
  simp only [inter_univ] at good
  exact ⟨t.accepted,t,⟨fun x => (good x).mpr,
    fun x d h => A.apart x ((good x).mp h) d⟩,rfl⟩

def price (A : Task J) := Nat.find A.possible

theorem optimal (A : Task J) : ∃ t, A.fits t ∧ t.accepted = A.price :=
  Nat.find_spec A.possible

theorem lower {A : Task J} {t : Tree J} (h : A.fits t) : A.price ≤ t.accepted :=
  Nat.find_min' A.possible ⟨t,h,rfl⟩

theorem left_nonempty {A : Task J} (h : A.price ≠ 0) : ∃ x, A.up x := by
  by_contra! empty
  have ok : A.fits (.leaf False) :=
    ⟨fun x hx => (empty x hx).elim,fun _ _ => id⟩
  have := lower ok
  simp [Tree.accepted] at this
  exact h this

theorem right_nonempty {A : Task J} (h : 1 < A.price) : ∃ x, A.down x := by
  by_contra! empty
  have ok : A.fits (.leaf True) :=
    ⟨fun _ _ => trivial,fun x hx => (empty x hx).elim⟩
  have := lower ok
  simp [Tree.accepted] at this
  exact (not_le.mpr h) this

theorem at_least_one {A : Task J} {x : Finset J} (yes : A.up x) : 1 ≤ A.price := by
  obtain ⟨t,ok,eq⟩ := A.optimal
  exact eq ▸ Tree.yes_leaf (ok.1 x yes)

theorem smaller (A : Task J) (j : J) (b : Prop) : (A.pin j b).price ≤ A.price := by
  obtain ⟨t,ok,eq⟩ := A.optimal
  rw [← eq]
  exact lower ⟨fun x h => ok.1 x h.1,fun x h => ok.2 x h.1⟩

theorem split (A : Task J) (j : J) :
    A.price ≤ (A.pin j False).price + (A.pin j True).price := by
  obtain ⟨u,lo,l⟩ := (A.pin j False).optimal
  obtain ⟨v,hi,r⟩ := (A.pin j True).optimal
  rw [← l,← r]
  change A.price ≤ (Tree.node j u v).accepted
  apply lower
  constructor
  · intro x h
    rw [Tree.read]
    split
    · next yes => exact hi.1 x ⟨h,iff_true_intro yes⟩
    · next no => exact lo.1 x ⟨h,iff_false_intro no⟩
  · intro x h
    rw [Tree.read]
    split
    · next yes => exact hi.2 x ⟨h,iff_true_intro yes⟩
    · next no => exact lo.2 x ⟨h,iff_false_intro no⟩

end Task
end Direct.Ordered
