import Std

namespace FourFlows

/-- The three nonzero elements of the Klein group. -/
inductive Colour where
  | a | b | c
  deriving BEq, DecidableEq

open Colour

def proper (x y z : Colour) : Bool := x != y && y != z && x != z

/-- The forced colour at a vertex given the other two, with an
    arbitrary default on equal inputs. -/
def third (x y : Colour) : Colour :=
  if x == a || y == a then (if x == b || y == b then c else b) else a

theorem forced {x y z : Colour} (h : proper x y z = true) : z = third x y := by
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

def allThree (P : Colour → Bool) := P a && P b && P c

theorem each {P : Colour → Bool} (h : allThree P = true) (x : Colour) : P x = true := by
  simp only [allThree, Bool.and_eq_true] at h
  cases x
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- x are the five outer edges, y the spokes and z the inner
    edges, indexed by their starting position with steps 1 and 2. -/
def valid (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Colour) : Bool :=
  proper x4 x0 y0 && proper x0 x1 y1 && proper x1 x2 y2 &&
  proper x2 x3 y3 && proper x3 x4 y4 &&
  proper z0 y2 z2 && proper z2 y4 z4 && proper z4 y1 z1 &&
  proper z1 y3 z3 && proper z3 y0 z0

def attempt (x0 x1 x2 x3 x4 z0 : Colour) : Bool :=
  let y0 := third x4 x0
  let y1 := third x0 x1
  let y2 := third x1 x2
  let y3 := third x2 x3
  let y4 := third x3 x4
  let z2 := third z0 y2
  let z4 := third z2 y4
  let z1 := third z4 y1
  let z3 := third z1 y3
  valid x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem exhausted :
    (allThree fun x0 => allThree fun x1 => allThree fun x2 =>
     allThree fun x3 => allThree fun x4 => allThree fun z0 =>
     !(attempt x0 x1 x2 x3 x4 z0)) = true := by decide +kernel

theorem petersen (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Colour) :
    valid x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 ≠ true := by
  intro ok
  have h := ok
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,g2⟩,g4⟩,g1⟩,g3⟩,_⟩ := h
  rw [forced g3, forced g1, forced g4, forced g2,
      forced h4, forced h3, forced h2, forced h1, forced h0] at ok
  have no := each (each (each (each (each (each exhausted x0) x1) x2) x3) x4) z0
  change attempt x0 x1 x2 x3 x4 z0 = true at ok
  rw [ok] at no
  contradiction

end FourFlows
