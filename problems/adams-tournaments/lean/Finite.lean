import Std

namespace Adam

-- The pair i < j occupies bit j*(j-1)/2+i.
def edgeBit (i j : Nat) := max i j * (max i j - 1) / 2 + min i j

def arc (m i j : Nat) : Bool :=
  i != j && (m.testBit (edgeBit i j) == (i < j))

-- All nonempty simple paths starting at root are grown by removing each
-- chosen vertex. A path is counted upon closure to its least vertex.
def extensions (m root last : Nat) (available : List Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 => ((available.filter (arc m last)).map fun next =>
      (if arc m next root then 1 else 0) +
      extensions m root next (available.erase next) fuel).sum

def cycles (n m : Nat) := ((List.range n).map fun r =>
  extensions m r r ((List.range n).filter (r < ·)) n).sum

def descends (n m : Nat) := (List.range (n*(n-1)/2)).any fun e =>
  cycles n (m ^^^ (2^e)) < cycles n m

def passes (n : Nat) := (List.range (2^(n*(n-1)/2))).all fun m =>
  cycles n m == 0 || descends n m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem through_four : (List.range 5).all passes = true := by decide

theorem through_five : (List.range 6).all passes = true := by native_decide

#print axioms through_four
#print axioms through_five
end Adam
