import WeakCycles
import WeakExamples

/-! Import tests with a vanishing determinant, a flat row, and an
inadmissible attempt to use a zero as the sign of a rim tetrahedron. -/
open PairedCycles
namespace PairedCycles.Weak
open Sign

example : Row neg neg zero pos pos := Row.gap2 false
example : Row zero zero zero zero zero := Row.flat
example : triple neg zero neg = false := rfl
example : triple zero zero pos = false := rfl
example : triple zero neg neg = true := rfl

example : ¬ Agrees (fun _ _ _ _ => zero) [R 0 1 2 3 true] := by
  intro h
  have bad : zero = pos := h.1
  contradiction

/-- A single zero at 0123, with positive signs on the other quadruples. -/
private def oneZero : Word := fun _ _ _ d => if d = 3 then zero else pos

example : Solution 5 oneZero := by
  apply fillP oneZero 3 true (by decide)
  exact ⟨rfl, rfl⟩

example (w : Word) (h : Packet 7 w) : Flat 7 w ∨ Covered7 w :=
  cover7 w h

example (w : Word) (h : Packet 7 w) (nz : ¬Flat 7 w) :
    ∃ tour, check 7 tour = true ∧ Agrees w tour :=
  (seven w h nz).2

example (w : Word) (h : Packet 7 w) (nz : ¬Flat 7 w) :
    ∃ i b, i < 7 ∧ (S w i b ∨ T w i true) :=
  fixed7 w h nz true

end PairedCycles.Weak

#print axioms PairedCycles.Weak.Row.projections
#print axioms PairedCycles.Weak.allZero
#print axioms PairedCycles.Weak.cover5
#print axioms PairedCycles.Weak.cover7
#print axioms PairedCycles.Weak.fillP
#print axioms PairedCycles.Weak.fillS
#print axioms PairedCycles.Weak.fillT
#print axioms PairedCycles.Weak.five
#print axioms PairedCycles.Weak.seven
#print axioms PairedCycles.Weak.five_or_seven

#print axioms PairedCycles.Weak.adjacent7
#print axioms PairedCycles.Weak.fixed7
#print axioms PairedCycles.Weak.Examples.first
#print axioms PairedCycles.Weak.Examples.second
