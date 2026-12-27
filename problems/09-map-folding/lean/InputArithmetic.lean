import BitRanks
import PackedRules

/-! The address and transition formulas specialized to input bits. -/
namespace Morgan.Packed
open ThreeRows.Bounded.Bits

def columns (w : Word) := (w.size+2)/3
def mid (w : Word) (c : Nat) :=
  digit w (br (less (c+1) (columns w)) (2*c+1) (2*c))
def north (w : Word) (c : Nat) := digit w (2*c)
def south (w : Word) (c : Nat) := digit w (2*columns w-1+c)
def vertex (w : Word) (c : Nat) :=
  same ((north w c+south w c+mid w c+mid w (c+1))%2) 1
def go (w : Word) (r : Nat) :=
  br (less r (columns w)) (same (mid w r) (mid w 0))
     (1-same (mid w (2*columns w-1-r)) (mid w 0))
def symbol (w : Word) (r : Nat) :=
  let n := columns w
  let c := br (less r n) r (2*n-r)
  let east := same (north w (c-1)) (mid w (c-1))
  let convex := same east (go w (c-1))
  let inner := same (less r n) convex
  br (same r 0 + same r n) 3
    (br (same (mid w (c-1)) (mid w c)) east (3-inner))

def request (w : Word) (p a : Nat) :=
  query (columns w) w.size p a (symbol w) (go w) (vertex w)

end Morgan.Packed
