import Std

/-! Local check of the new pair of paths through the punctured disk.
Face labels are the zero-based labels in the pentagons/patch.json file
at revision 81338b27. This file needs only the Lean standard library.
-/
namespace Puncture

def faces : List (List Nat) :=
  [[0,1,2], [0,3,1], [2,1,4], [0,2,5], [0,6,3],
   [1,3,7], [1,8,4], [2,4,9], [2,9,5], [0,5,6],
   [3,6,10], [3,10,7], [1,7,11], [1,12,8], [4,8,13],
   [9,4,13], [5,9,14], [6,5,14], [6,15,10], [7,10,16],
   [11,7,16], [1,11,12], [8,12,17], [8,17,13], [9,13,18],
   [9,18,14], [6,14,19], [6,20,15], [10,15,16], [11,16,21],
   [12,11,21], [12,21,17], [13,17,22], [18,13,22], [19,14,18],
   [6,19,20], [15,20,21], [15,21,16], [17,21,22], [18,22,23],
   [19,18,23], [20,19,23], [20,23,21], [21,23,22]]

def rim : List Nat := [13,22,18,9,4,13]

def first : List Nat := [25,16,8,7]

def second : List Nat :=
  [14,6,2,0,3,9,17,26,34,40,39,43,38,31,30,29,37,36,42,41,35,27,18,28,19,20,12,21,13,22,23,32]

def face (i : Nat) : List Nat := faces[i]?.getD []

def inside (i : Nat) : Bool :=
  !(i == 15 || i == 24 || i == 33) && !(face i).contains 3

def edge (i j : Nat) : Bool :=
  ((face i).filter fun v => (face j).contains v).length == 2

def port (i s : Nat) : Bool :=
  s < 5 && (face i).contains (rim[s]?.getD 24) &&
    (face i).contains (rim[s+1]?.getD 24)

def route (xs : List Nat) (s t : Nat) : Bool :=
  port (xs.head?.getD 44) s && port (xs.getLast?.getD 44) t &&
    (xs.zip xs.tail).all fun ij => edge ij.1 ij.2

def complete : Bool :=
  let both := first ++ second
  (both.all fun i => i < 44) &&
    ((List.range 44).all fun i => both.count i == if inside i then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem test : route first 2 3 = true ∧ route second 4 0 = true ∧
    complete = true := by decide

#print axioms test

end Puncture
