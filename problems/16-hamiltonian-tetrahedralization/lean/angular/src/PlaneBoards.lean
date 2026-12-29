import PlaneDrawing
import ThreeTurnCharges
import InteriorCharges

/-!
# Adapter for both unmodified charge checkers

All availability and endpoint values are defined from a planar drawing.
A proved Boolean trace can be used directly. In particular neither the
free bits nor the assignment of charges are user inputs.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

namespace Ordinary
open ThreeTurnCharges

def layout (B : Board) : Layout where
  eligible := B.eligible
  site := fun i b => if b then (B.edge i).y else (B.edge i).x
  face := fun i b => if b then (B.edge i).b else (B.edge i).a
  rim := B.boundary

def reality (B : Board) (D : Scene) : Realization where
  free := fun i => decide ((D.chain i).CanChange)
  owner := SiteOf (layout B) D

def Usable (B : Board) (D : Scene) (i : Nat) :=
  B.eligible i = true ∧ (D.chain i).CanChange

variable {B : Board} {D : Scene} {i : Nat} {C : Table}

theorem denied (bad : Blocked B (reality B D) i) : Denied (layout B) D i := by
  have miss : ¬(D.chain i).CanChange := of_decide_eq_false bad.2
  refine ⟨bad.1,?_⟩
  rintro (yes | ⟨impossible,_⟩)
  · exact miss yes
  · cases impossible

theorem usable (ok : Available B (reality B D) i) : Usable B D i :=
  ⟨ok.1,of_decide_eq_true ok.2⟩

/-- All four fields of the old ordinary-side rule, including the cap
of two charges at a site, follow from straight local fans. -/
theorem lawful (h : Straight (layout B) D) : Lawful B (reality B D) := by
  constructor
  · intro j _
    change (if (D.chain j).pay then (B.edge j).y else (B.edge j).x) = (B.edge j).x ∨
      (if (D.chain j).pay then (B.edge j).y else (B.edge j).x) = (B.edge j).y
    cases (D.chain j).pay
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro j blocked
    exact h.interior (denied blocked)
  · intro j k u v ne same
    obtain ⟨p,q,e⟩ := h.neighbors (denied u) (denied v) ne same
    simp only [Board.consecutive,Bool.or_eq_true,beq_iff_eq]
    cases p <;> cases q
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · intro j k l u v w jk jl kl one two
    exact h.capacity (denied u) (denied v) (denied w) jk jl kl rfl one.symm two.symm

theorem from_cover (h : Straight (layout B) D)
    (result : ∀ g, Lawful B g → Common B g C) :
    ∃ row ∈ C, Usable B D row.1 ∧ Usable B D row.2 := by
  obtain ⟨row,member,f,g⟩ := result _ (lawful h)
  exact ⟨row,member,usable f,usable g⟩

theorem selection (h : Straight (layout B) D) (trace : Trace)
    (verified : check B C (seed C) trace = true) :
    ∃ row ∈ C, Usable B D row.1 ∧ Usable B D row.2 :=
  from_cover h (cover_sound trace verified)

end Ordinary

namespace Interior
open InteriorCharges

def layout (B : Board) : Layout where
  eligible := B.eligible
  site := B.atEnd
  face := fun i b => byte B.faces (2*i + if b then 1 else 0)
  rim := bit B.rim
  special := bit B.fixed

def reality (B : Board) (D : Scene) : Realization where
  free := fun i => decide (Offered (layout B) D i)
  owner := fun i => (D.chain i).pay

def Usable (B : Board) (D : Scene) (i : Nat) :=
  B.eligible i = true ∧ ((D.chain i).CanChange ∨
    (bit B.fixed i = true ∧ (D.chain i).inner ≠ []))

variable {B : Board} {D : Scene} {i C : Nat} {U : Pool}

theorem denied (bad : Blocked B (reality B D) i) : Denied (layout B) D i :=
  ⟨bad.1,of_decide_eq_false bad.2⟩

theorem usable (ok : Available B (reality B D) i) : Usable B D i :=
  ⟨ok.1,show Offered (layout B) D i from of_decide_eq_true ok.2⟩

theorem angles (h : Straight (layout B) D) : Angles B (reality B D) := by
  constructor
  · intro j blocked
    exact h.interior (denied blocked)
  · intro j k u v ne same
    obtain ⟨p,q,e⟩ := h.neighbors (denied u) (denied v) ne same
    simp only [Board.consecutive,Bool.or_eq_true,Nat.beq_eq]
    cases p <;> cases q
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

theorem from_conflict (h : Straight (layout B) D)
    (result : ∀ g, Angles B g → Found B g U) :
    ∃ i, U i = true ∧ Usable B D i := by
  obtain ⟨j,present,ok⟩ := result _ (angles h)
  exact ⟨j,present,usable ok⟩

theorem single (h : Straight (layout B) D) {there back : List Nat}
    (ok : conflict B U i there back = true) :
    ∃ j, U j = true ∧ Usable B D j :=
  from_conflict h (fun _ law => conflict_sound law ok)

def Selection (B : Board) (C : Nat) (D : Scene) : Prop :=
  ∃ i j, row B C i j = true ∧ Usable B D i ∧ Usable B D j

theorem usable_row (result : Common B C (reality B D)) : Selection B C D := by
  obtain ⟨i,j,r,u,v⟩ := result
  exact ⟨i,j,r,usable u,usable v⟩

theorem from_angles (h : Straight (layout B) D)
    (result : ∀ g, Angles B g → Common B C g) : Selection B C D :=
  usable_row (result _ (angles h))

theorem elementary (h : Straight (layout B) D) (trace : Trace)
    (verified : check B C (seed B C) trace = true) (empty : B.groups = []) :
    Selection B C D :=
  from_angles h (angles_only trace verified empty)

end Interior

#print axioms Ordinary.lawful
#print axioms Ordinary.selection
#print axioms Interior.angles
#print axioms Interior.single
#print axioms Interior.elementary

end PlaneCharge
