import Std

/-! Arithmetic of a passage with a retained end cell.
A Strip records clean pieces, marked intervals and exceptional clean turns.
The two outside levels are 2 and 0. Charges aggregate the contributions
of the connected components of the missing original cells. -/

namespace Retention

/-- Up steps are clean passages. A turn may reset the level and is clean.
A gap records a whole marked interval, whose internal order is immaterial. -/
inductive Strip : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil {i : Nat} : i ≤ 2 → Strip i i 0 0 0
  | up {i j h c r b : Nat} : Strip i j c r b → j < h → h ≤ 2 →
      Strip i h (c+1) r b
  | turn {i j h c r b : Nat} : Strip i j c r b → h ≤ 2 →
      Strip i h (c+1) r (b+1)
  | gap {i j h c r b : Nat} : Strip i j c r b → h ≤ 2 →
      Strip i h c (r+1) b

theorem potential {i j c r b : Nat} (p : Strip i j c r b) :
    j ≤ 2 ∧ c+i ≤ j+2*r+3*b := by
  induction p with
  | nil le => omega
  | up _ _ _ ih => omega
  | turn _ _ ih => omega
  | gap _ _ ih => omega

theorem clean {c r b : Nat} (path : Strip 2 0 c r b) (uniqueTurn : b ≤ 1) :
    c ≤ 2*r+1 := by
  have := potential path
  omega

/-- Size two is reduced to at most one marked piece. A larger component
of width w uses at least two cells in each intermediate piece. -/
inductive Charges : Nat → Nat → Prop where
  | nil : Charges 0 0
  | pair {t z : Nat} : Charges t z → Charges (t+2) (z+3)
  | large {t z s w : Nat} : Charges t z → 3 ≤ s → 2*w ≤ s+2 →
      Charges (t+s) (z+w+2)

theorem expense {t z : Nat} (ledger : Charges t z) : 2*z ≤ 3*t := by
  induction ledger with
  | nil => omega
  | pair _ ih => omega
  | large _ _ _ ih => omega

/-- Marked widths plus twice the number of marked intervals do not
exceed the sum of individual charges. -/
theorem loss {n c r b t z : Nat} (path : Strip 2 0 c r b)
    (uniqueTurn : b ≤ 1) (ledger : Charges t z) (cover : n+2*r ≤ c+z) :
    2*n ≤ 3*t+2 := by
  have := clean path uniqueTurn
  have := expense ledger
  omega

theorem sharpBound {k c r b t z : Nat} (path : Strip 2 0 c r b)
    (uniqueTurn : b ≤ 1) (ledger : Charges t z) (cover : 3*k+1+2*r ≤ c+z) :
    2*k ≤ t := by
  have := loss (n := 3*k+1) path uniqueTurn ledger cover
  omega

theorem flipCount {k c r b t z f : Nat} (path : Strip 2 0 c r b)
    (uniqueTurn : b ≤ 1) (ledger : Charges t z)
    (cover : 3*k+1+2*r ≤ c+z) (twoPerFlip : t ≤ 2*f) : k ≤ f := by
  have := sharpBound path uniqueTurn ledger cover
  omega

/- The six-port list is the even part of the table for a regular piece.
An input or output code uses bits 0, 1 and 2 for its three contacts. -/
abbrev Row := List (Nat × Nat)

def regular : List Row :=
  [[(0,1),(3,4)],[(0,1),(3,5)],[(0,2),(3,4)],[(0,2),(3,5)],
   [(0,3),(1,5)],[(0,4),(1,5)],[(0,4),(2,5)],[(1,2),(3,4)],[(1,2),(3,5)]]

def last : List Row :=
  [[(0,1)],[(0,2)],[(0,2),(3,5)],[(0,3),(1,4)],[(0,3),(2,4)],
   [(0,4),(1,5)],[(1,2),(3,5)],[(1,2),(4,5)]]

def through (w : Row) : Bool :=
  w.all fun x => x.1 < 3 && x.2 ≥ 3

def ports (w : Row) (right : Bool) : Nat :=
  w.foldl (fun z x => z + (1 <<< (if right then x.2 - 3 else x.1))) 0

def inputs (w : Row) : Bool :=
  w.any fun x => x.1 < 3

def outputs (w : Row) : Bool :=
  w.any fun x => x.2 ≥ 3

theorem rise : ∀ w ∈ regular, inputs w = true ∧ outputs w = true ∧
    (through w = true → ports w false < ports w true) := by
  decide

theorem endRule : ∀ w ∈ last, inputs w = true ∧
    (through w = true → ports w true ≠ 5) := by
  decide

#print axioms potential
#print axioms clean
#print axioms expense
#print axioms loss
#print axioms sharpBound
#print axioms flipCount
#print axioms rise
#print axioms endRule

end Retention
