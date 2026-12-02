import Std.Tactic.BVDecide

namespace PetersenSpokes

abbrev Word := Nat → BitVec 2

def indices := [0,1,2,3,4]
def cycleOK (w : Word) (step : Nat) := indices.all fun i =>
  let j := (i+step)%5
  let k := (i+2*step)%5
  let l := (i+3*step)%5
  (w i != w j) && ((w i != w k) || (w j != w l))

-- At common index s, opposite ends u and v are the other ends
-- of the outer and inner edge. Equal cycle colors force both tests.
def atCorner (a b : Word) (m : Nat → Bool) (i j s u v : Nat) :=
  (a i != b j) || ((m s != m u) && (m s != m v))

def mixedOK (a b : Word) (m : Nat → Bool) := indices.all fun i =>
  let next := (i+1)%5
  -- Inner column j has ends j+2 and j+4, read modulo five.
  atCorner a b m i ((i+3)%5) i next ((i+2)%5) &&
  atCorner a b m i ((i+1)%5) i next ((i+3)%5) &&
  atCorner a b m i ((i+4)%5) next i ((i+3)%5) &&
  atCorner a b m i ((i+2)%5) next i ((i+4)%5)

set_option maxHeartbeats 4000000 in
theorem incompatible (a b : Word) (m : Nat → Bool) :
    ¬ (cycleOK a 1 = true ∧ cycleOK b 2 = true ∧ mixedOK a b m = true) := by
  simp only [cycleOK, indices, mixedOK, atCorner, List.all_cons, List.all_nil,
    Bool.and_true, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod]
  bv_decide

#print axioms incompatible
end PetersenSpokes
