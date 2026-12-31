import PackedOrder
import ClearOrder
import CapBalance

/-!
# Two and three rows in one model

A bit word is read by the same function at both heights, including
the rejection of malformed lengths. The interval machine runs on a
single tape. Its conservative clock does not claim the optimized RAM
bound. The three-row theorem is used unchanged.
-/
namespace Morgan.Packed
open ThreeRows ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau
open ThreeRows.Rectangles

theorem normalization : Normalization := by
  intro m a p f
  obtain ⟨w,h⟩ := f
  have b : m.width=(m.width-1)+1 := by omega
  obtain ⟨v,g,s,c⟩ := (Ribbon.unpack h a b).clear_order
  refine ⟨Ribbon.toRanks v,Ribbon.repack h a b g s,?_⟩
  have t : (Bank.ranks m.width (Ribbon.toRanks v)).wall = v := by
    funext i u;exact Ribbon.decoded i u v
  change Ribbon.Clear (m.width-1) (Bank.ranks m.width (Ribbon.toRanks v)).wall
  rwa [t]

theorem complete (w : Word) (h : atHeight 2 w) : Boundary.marked w :=
  complete_of_normal normalization w h

theorem recognizes_two (w : Word) : Boundary.marked w ↔ atHeight 2 w :=
  ⟨sound w,complete w⟩

theorem two_in_P : Deterministic (atHeight 2) := by
  have p : Boundary.marked=atHeight 2 := funext fun w => propext (recognizes_two w)
  rw [← p];exact Boundary.clock

theorem two_three_classification :
    Deterministic (atHeight 2) ∧ NPComplete (atHeight 3) ∧
      (Deterministic (atHeight 3) ↔ ∀ L, Deterministic L ↔ Nondeterministic L) :=
  ⟨two_in_P,three_classification⟩

#print axioms normalization
#print axioms recognizes_two
#print axioms two_in_P
#print axioms two_three_classification
end Morgan.Packed
