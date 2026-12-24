import Direct.CrownPort

/-! Unary maps for the two representations of an active section on crossing blocks. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {X Y Z : Type}

def varied (u : X → Bool) : Prop := (∃ x, u x = false) ∧ ∃ y, u y = true
def unchanging (w : Bool → Bool) (b : Bool) : Prop := ∀ t, w t = b
def identityMap (w : Bool → Bool) : Prop := ∀ t, w t = t
def rising (w : Bool → Bool) : Prop := w false = true → w true = true

theorem varied.fiber {u : X → Bool} (h : varied u) (b : Bool) : ∃ x, u x = b := by
  cases b
  · exact h.1
  exact h.2

theorem unary {w : Bool → Bool} (up : rising w) :
    identityMap w ∨ ∃ b, unchanging w b := by
  by_cases same : w false = w true
  · exact Or.inr ⟨w true, by intro b; cases b <;> first | exact same | rfl⟩
  left
  have h : w false = false :=
    Bool.eq_false_iff.mpr fun e => same (e.trans (up e).symm)
  have g : w true = true :=
    Bool.eq_true_of_not_eq_false fun e => same (h.trans e.symm)
  intro b
  cases b <;> assumption

theorem forces_id {w : Bool → Bool} (up : rising w) (avoid : ∀ b, ¬unchanging w b) :
    identityMap w := (unary up).resolve_right (by rintro ⟨b,h⟩;exact avoid b h)

/-- Sections with a common part X and two exclusive parts Y and Z.
The one-bit maps select the respective modules or a constant. -/
structure Corners (m : X → Y → Bool) (n : X → Z → Bool)
    (P : Z → Bool → Bool) (Q : Y → Bool → Bool) : Prop where
  law : ∀ x y z, P z (m x y) = Q y (n x z)
  left : ∀ z, rising (P z)
  right : ∀ y, rising (Q y)
  changes : ∃ x y z u v w, P z (m x y) ≠ P w (m u v)

variable {m : X → Y → Bool} {n : X → Z → Bool}
    {P : Z → Bool → Bool} {Q : Y → Bool → Bool}

theorem Corners.turn (d : Corners m n P Q) : Corners n m Q P := by
  refine ⟨fun x z y => (d.law x y z).symm,d.right,d.left,?_⟩
  obtain ⟨x,y,z,u,v,w,h⟩ := d.changes
  exact ⟨x,z,y,u,w,v,by rw [← d.law,← d.law]; exact h⟩

theorem Corners.active (d : Corners m n P Q)
    (u : ∃ y, varied (fun x => m x y)) : ∃ y, identityMap (Q y) := by
  by_contra no
  have eq (y : Y) : ∃ b, unchanging (Q y) b :=
    (unary (d.right y)).resolve_left (fun e => no ⟨y,e⟩)
  obtain ⟨y,t⟩ := u
  obtain ⟨b,p⟩ := eq y
  have all (z : Z) (a : Bool) : P z a = b := by
    obtain ⟨x,r⟩ := t.fiber a
    exact (congrArg (P z) r.symm).trans ((d.law x y z).trans (p _))
  obtain ⟨x,r,z,s,c,e,f⟩ := d.changes
  exact f ((all _ _).trans (all _ _).symm)

end Direct.Toll
