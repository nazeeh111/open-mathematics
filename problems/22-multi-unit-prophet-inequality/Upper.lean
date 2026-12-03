import Lean

namespace ProphetFour

def probabilityScale : Nat := 100000000000000

def valueScale : Nat := 1000000

structure Atom where
  value : Nat
  weight : Nat

def law : List Atom :=
  [⟨0, 99999999 * 321655⟩,
   ⟨447136, 99999999 * 93525⟩,
   ⟨666389, 99999999 * 311961⟩,
   ⟨1000000, 99999999 * 272859⟩,
   ⟨20100400000000, 1000000⟩]

def sumLaw (f : Atom → Nat) : Nat :=
  (law.map fun atom => atom.weight * f atom).sum

-- The two coordinates count one and two available selections, respectively.
-- At horizon t, both coordinates are scaled by valueScale * probabilityScale ^ t.
def bellman : Nat → Nat × Nat
  | 0 => (0, 0)
  | t + 1 =>
    let (one, two) := bellman t
    let amount (atom : Atom) := atom.value * probabilityScale ^ t
    (sumLaw fun atom => max one (amount atom),
     sumLaw fun atom => max two (amount atom + one))

-- For each gap, the sum of the two largest observations crosses that gap
-- once for each of the first two observations above it. The weighted count
-- is 2*D^4 minus twice the count of zero exceedances and once the count of one.
def prophetGap (width below : Nat) : Nat :=
  width * (2 * probabilityScale ^ 4 -
    (2 * below ^ 4 + 4 * (probabilityScale - below) * below ^ 3))

def prophetFrom : List Atom → Nat → Nat → Nat
  | [], _, _ => 0
  | atom :: tail, previous, below =>
    prophetGap (atom.value - previous) below +
      prophetFrom tail atom.value (below + atom.weight)

def prophet : Nat := prophetFrom law 0 0

theorem law_normalized : sumLaw (fun _ => 1) = probabilityScale := by decide

theorem prophet_positive : 0 < prophet := by decide

theorem online_exact :
    (bellman 4).2 =
      215942539994572437773134719330826081676792915065399363407910571 := by decide

theorem prophet_exact :
    prophet =
      237781467545269029790523531257957523462339066918477039615986742 := by decide

theorem online_below_ninety_one_percent :
    100 * (bellman 4).2 < 91 * prophet := by decide

#print axioms law_normalized
#print axioms prophet_positive
#print axioms online_exact
#print axioms prophet_exact
#print axioms online_below_ninety_one_percent

end ProphetFour
