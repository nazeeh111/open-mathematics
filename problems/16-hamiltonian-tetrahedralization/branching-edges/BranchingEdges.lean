import Std

/-!
Cells use indices in the string `abcdijklABCDpIJKL`, starting at zero.
The geometric checks that each replacement gives a mesh are external to
this file. The order of sites is fixed in each cell to check equality as sets.
-/

namespace BranchingEdges

abbrev Cell := List Nat

def legal (vertices : List Nat) (c : Cell) : Bool :=
  match c with
  | [u,v,w,x] =>
      decide (u < v ∧ v < w ∧ w < x) && c.all (fun a => vertices.contains a)
  | _ => false

def adj (u v : Cell) : Bool :=
  (u.filter (fun a => v.contains a)).length == 3

def valid (vertices : List Nat) (w : List Cell) : Bool :=
  w.all (legal vertices) &&
  w.eraseDups.length == w.length &&
  vertices.all (fun a => w.any (fun c => c.contains a)) &&
  (w.zip w.tail).all (fun p => adj p.1 p.2) &&
  [0,1,3].all (fun a => (w.headD []).contains a) &&
  [1,2,3].all (fun a => (w.reverse.headD []).contains a)

def inspect (vertices : List Nat) (w : List Cell) :
    List (Nat × List Cell) → Bool
  | [] => w.length == 24
  | (v, u) :: rest =>
    !vertices.contains v && valid (v :: vertices) u &&
    decide ((w.filter (fun c => !u.contains c)).length ≤ 2) &&
    inspect (v :: vertices) u rest

def records : List (Nat × List Cell) :=
  [  (12, [[0,1,3,12], [1,2,3,12]]),
  (4, [[0,1,3,4], [0,3,4,12], [1,3,4,12], [1,2,3,12]]),
  (5, [[0,1,3,4], [0,3,4,12], [1,3,4,12], [1,3,5,12], [2,3,5,12], [1,2,3,5]]),
  (8, [[0,1,3,4], [0,3,4,12], [0,3,8,12], [0,4,8,12], [1,4,8,12], [1,3,4,12], [1,3,5,12], [2,3,5,12], [1,2,3,5]]),
  (7, [[0,1,3,4], [0,3,4,12], [0,3,7,12], [3,7,8,12], [0,7,8,12], [0,4,8,12], [1,4,8,12], [1,3,4,12], [1,3,5,12], [2,3,5,12], [1,2,3,5]]),
  (9, [[0,1,3,4], [1,3,4,12], [0,3,4,12], [0,3,7,12], [3,7,8,12], [0,7,8,12], [0,4,8,12], [4,8,9,12], [1,4,9,12], [1,5,9,12], [2,5,9,12], [2,3,5,12], [1,3,5,12], [1,2,3,5]]),
  (10, [[0,1,3,4], [1,3,4,12], [0,3,4,12], [0,3,7,12], [3,7,8,12], [0,7,8,12], [0,4,8,12], [4,8,9,12], [1,4,9,12], [1,5,9,12], [5,9,10,12], [2,5,10,12], [2,3,10,12], [2,3,5,12], [1,3,5,12], [1,2,3,5]]),
  (6, [[0,1,3,4], [1,3,4,12], [0,3,4,12], [0,3,7,12], [3,7,8,12], [0,7,8,12], [0,4,8,12], [4,8,9,12], [1,4,9,12], [1,5,9,12], [5,9,10,12], [2,5,10,12], [2,6,10,12], [3,6,10,12], [2,3,6,12], [2,3,5,12], [1,3,5,12], [1,2,3,5]]),
  (11, [[0,1,3,4], [1,3,4,12], [1,4,9,12], [4,8,9,12], [0,4,8,12], [0,3,4,12], [0,3,7,12], [0,7,8,12], [7,8,11,12], [3,7,11,12], [3,6,11,12], [6,10,11,12], [2,6,10,12], [2,3,6,12], [2,3,5,12], [2,5,10,12], [5,9,10,12], [1,5,9,12], [1,3,5,12], [1,2,3,5]]),
  (13, [[0,1,3,4], [1,3,4,12], [1,4,9,12], [4,9,12,13], [4,8,12,13], [0,4,8,12], [0,3,4,12], [0,3,7,12], [0,7,8,12], [7,8,11,12], [3,7,11,12], [3,6,11,12], [6,10,11,12], [2,6,10,12], [2,3,6,12], [2,3,5,12], [2,5,10,12], [5,9,10,12], [1,5,9,12], [1,3,5,12], [1,2,3,5]]),
  (14, [[0,1,3,4], [1,3,4,12], [1,4,9,12], [4,9,12,13], [4,8,12,13], [0,4,8,12], [0,3,4,12], [0,3,7,12], [0,7,8,12], [7,8,11,12], [3,7,11,12], [3,6,11,12], [6,10,11,12], [2,6,10,12], [2,3,6,12], [2,3,5,12], [2,5,10,12], [5,10,12,14], [5,9,12,14], [1,5,9,12], [1,3,5,12], [1,2,3,5]]),
  (15, [[0,1,3,4], [1,3,4,12], [1,4,9,12], [4,9,12,13], [4,8,12,13], [0,4,8,12], [0,3,4,12], [0,3,7,12], [0,7,8,12], [7,8,11,12], [3,7,11,12], [3,6,11,12], [6,11,12,15], [6,10,12,15], [2,6,10,12], [2,3,6,12], [2,3,5,12], [2,5,10,12], [5,10,12,14], [5,9,12,14], [1,5,9,12], [1,3,5,12], [1,2,3,5]]),
  (16, [[0,1,3,4], [1,3,4,12], [1,4,9,12], [4,9,12,13], [4,8,12,13], [0,4,8,12], [0,3,4,12], [0,3,7,12], [0,7,8,12], [7,8,12,16], [7,11,12,16], [3,7,11,12], [3,6,11,12], [6,11,12,15], [6,10,12,15], [2,6,10,12], [2,3,6,12], [2,3,5,12], [2,5,10,12], [5,10,12,14], [5,9,12,14], [1,5,9,12], [1,3,5,12], [1,2,3,5]])]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem passages :
    records.length = 13 ∧ inspect [0,1,2,3] [[0,1,2,3]] records = true := by
  decide +kernel

/-- The arithmetic after grouping lost cells by face adjacency. -/
theorem exterior (missing lost runs clusters edges : Nat)
    (connectivity : missing + clusters ≤ edges + runs)
    (boundary : edges ≤ 2*lost + clusters) :
    missing ≤ 2*lost + runs := by omega

theorem meshCost {width red blue missing b s : Nat}
    (cut : width ≤ red + blue)
    (guards : red ≤ b + 2*s)
    (different : blue ≤ missing)
    (components : missing ≤ 2*b + s + 1) :
    width ≤ 3*b + 3*s + 1 := by omega

theorem finalCost {width red blue missing c runs : Nat}
    (cut : width ≤ red + blue)
    (guards : red ≤ c + 2*runs)
    (different : blue ≤ missing)
    (components : missing ≤ runs + c) :
    width ≤ 2*c + 3*runs := by omega

end BranchingEdges

#print axioms BranchingEdges.passages
#print axioms BranchingEdges.exterior
#print axioms BranchingEdges.meshCost
#print axioms BranchingEdges.finalCost
