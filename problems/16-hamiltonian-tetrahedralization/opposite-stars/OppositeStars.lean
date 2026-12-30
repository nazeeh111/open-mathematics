import Std

/-! Local incidences, piece counts, and a lower bound on the length of a sequence
of strict flips. Geometry and the splitting argument are in the accompanying text. -/
namespace OppositeStars

/-- For a quadrilateral in cyclic order, a common diagonal puts its
marked sides in distinct columns exactly when none of the two pairs
of sides at its end triangles is fully marked. -/
def separated (a b c d : Bool) : Bool :=
  (!(a && b) && !(c && d)) || (!(b && c) && !(d && a))

theorem twoColumns (a b c d : Bool) :
    separated a b c d = true ↔
      a.toNat + b.toNat + c.toNat + d.toNat ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The pole cells in a quadrilateral with different diagonals.
Two of the four active positions lead to each row cell. -/
inductive Corner where
  | x₀ | x₁ | y₀ | y₁
  deriving DecidableEq, Repr

open Corner

def around : Corner → Corner
  | x₀ => y₀
  | y₀ => x₁
  | x₁ => y₁
  | y₁ => x₀

/-- Omit the position immediately preceding c. The other three
required connections form a path on all four distinct pole cells. -/
theorem threePositions (c : Corner) :
    let d := around c
    let e := around d
    let f := around e
    [c,d,e,f].Nodup ∧ around f = c := by
  cases c <;> decide

/-- Root each piece at its entering side. A triangle can have at
most one child and a quadrilateral at most two. -/
inductive Pieces where
  | triangle
  | extend (t : Pieces)
  | quadrilateral
  | appendQuad (t : Pieces)
  | fork (l r : Pieces)

namespace Pieces

/-- Number of triangles after drawing one diagonal per quadrilateral. -/
def area : Pieces → Nat
  | triangle => 1
  | extend t => 1 + t.area
  | quadrilateral => 2
  | appendQuad t => 2 + t.area
  | fork l r => 2 + l.area + r.area

def forks : Pieces → Nat
  | triangle | quadrilateral => 0
  | extend t | appendQuad t => t.forks
  | fork l r => 1 + l.forks + r.forks

def excess : Pieces → Nat
  | triangle => 0
  | extend t => 1 + t.excess
  | quadrilateral => 1
  | appendQuad t => 2 + t.excess
  | fork l r => l.excess + r.excess

theorem identity (t : Pieces) : t.area = 3*t.forks + 1 + t.excess := by
  induction t <;> simp_all [area, forks, excess] <;> omega

theorem optimum (t : Pieces) : t.forks ≤ (t.area - 1)/3 := by
  have := t.identity
  omega

end Pieces

/-- A cell count and an indicator of presence of the marked edge.
A forward flip increases the cell count and loses no edge.
A backward flip decreases it and may remove the edge. -/
inductive Steps : Nat → Bool → Nat → Bool → Nat → Prop where
  | initial (m : Nat) (b : Bool) : Steps m b m b 0
  | forward {m n r : Nat} {a b c : Bool}
      (h : Steps m a n b r) (kept : b = true → c = true) :
      Steps m a (n+1) c (r+1)
  | backward {m n r : Nat} {a b c : Bool}
      (h : Steps m a (n+1) b r) :
      Steps m a n c (r+1)

theorem stepsBound {m n r : Nat} {a b : Bool} (h : Steps m a n b r) :
    n + (if a && !b then 2 else 0) ≤ m + r := by
  induction h with
  | initial b => cases b <;> simp
  | @forward n r a b c h kept ih =>
    cases a <;> cases b <;> cases c <;> simp_all <;> omega
  | @backward n r a b c h ih =>
    cases a <;> cases b <;> cases c <;> simp_all <;> omega

theorem edgeRemoved {m n r : Nat} (h : Steps m true n false r) :
    n + 2 ≤ m + r := by
  simpa using stepsBound h

#print axioms twoColumns
#print axioms threePositions
#print axioms Pieces.identity
#print axioms Pieces.optimum
#print axioms edgeRemoved

end OppositeStars
