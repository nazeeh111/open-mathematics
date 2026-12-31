import BooleanCaps
import ClassificationTwo

/-! The statement in terms of the Boolean interval grammar,
including all local tests and malformed raw inputs. -/
namespace Morgan.Packed
open Comb Bank ThreeRows ThreeRows.Bounded ThreeRows.Bounded.Bits
open ThreeRows.Bounded.Tableau ThreeRows.Rectangles

def cubicLanguage (w : Word) :=
  w.size=3*columns w-2 ∧ (∀ i, i+1<columns w → vertex w i=1) ∧
    ∃ k, Anchor (strip w) k ∧ DiskWords.TwoCorners (DiskWords.contour (layout (strip w) k))

theorem parsed_two (w : Word) (h : atHeight 2 w) : Parsed (strip w) := by
  obtain ⟨n,l,f⟩ := (at_two w).mp h
  have ok := local_checks (w:=w) l f
  have a := agreement (w:=w) n l ok
  obtain ⟨r,t,z⟩ := normalization _ a.rows (by rw [a.cols];exact a.nonempty) f
  obtain ⟨k,b,p,q⟩ := Bank.splitLinear a t z
  exact together b p q

theorem cubic_correct (w : Word) : cubicLanguage w ↔ atHeight 2 w := by
  constructor
  · rintro ⟨l,v,k,g,s⟩
    exact sound w (recognize l v ⟨k,g,DiskWords.opened_two.mpr s⟩)
  intro h
  obtain ⟨_,l,f⟩ := (at_two w).mp h
  obtain ⟨k,g,t⟩ := parsed_two w h
  exact ⟨l,local_checks (w:=w) l f,k,g,DiskWords.opened_two.mp t⟩

theorem cubic_eq_machine : cubicLanguage=Boundary.marked :=
  funext fun w => propext ((cubic_correct w).trans (recognizes_two w).symm)

theorem polynomial_interval : Deterministic cubicLanguage := by
  rw [cubic_eq_machine];exact Boundary.clock

#print axioms cubic_correct
#print axioms cubic_eq_machine
#print axioms polynomial_interval
end Morgan.Packed
