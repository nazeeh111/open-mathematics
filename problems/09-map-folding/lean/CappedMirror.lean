import Std

/-!
Finite diagonal witnesses for the capped mirrored clause pair. This file
does not enumerate the full order space.
-/

namespace MapFolding.CappedMirror

def labels := "010100101010010100110011110010110100100110111000010111111001100100000101101001000011110100101101001111100001111011101011011100100110110011011000100"

private def halfWidth := 15
private def width := 30
private def cells := List.range (3*width)

private def creases : List (Nat × Nat × Nat) :=
  cells.flatMap fun a =>
    (if a % width + 1 < width then [(a,a+1,a % width % 2)] else []) ++
    (if a < 2*width then [(a,a+width,2 + a/width % 2)] else [])

private def directed : List (Nat × Nat × Nat) :=
  (creases.zip labels.toList).map fun ((a,b,page),bit) =>
    if (bit == '1') == ((a/width + a%width) % 2 == 1) then (a,b,page) else (b,a,page)

set_option maxRecDepth 20000 in
theorem complete_labels :
    labels.length = creases.length ∧
    labels.toList.all (fun bit => bit == '0' || bit == '1') = true := by
  decide

private def halfWitnesses : List (List Nat) :=
  [[2,15,0,1,16,31,32,17,18,33,30,3,8,40,41,9,10,11,14,44,29,26,27,28,43,13,12,42,25,24,21,20,35,36,39,38,37,5,6,7,4,34,19,22,23],
   [2,15,0,1,16,31,32,17,18,33,30,3,8,9,10,11,14,40,41,44,29,26,25,24,27,28,21,20,35,36,43,42,39,38,37,5,6,13,12,7,4,34,19,22,23],
   [2,15,0,1,16,31,32,17,18,33,30,3,8,40,41,9,10,11,14,44,29,26,27,28,43,13,12,42,25,24,21,20,35,36,39,5,6,7,4,38,37,34,19,22,23],
   [2,15,0,1,16,31,32,17,18,33,30,3,8,9,10,11,14,40,41,44,29,26,25,24,27,28,21,20,35,36,43,42,39,5,6,13,12,7,4,38,37,34,19,22,23],
   [2,15,0,1,16,31,32,17,18,33,30,3,8,40,41,9,10,11,14,44,29,26,25,24,21,20,35,5,6,36,27,28,43,13,12,42,39,38,37,7,4,34,19,22,23],
   [2,15,0,1,16,31,32,17,18,33,30,3,8,9,10,11,14,40,41,44,29,26,25,24,21,20,35,5,6,36,27,28,43,42,39,13,12,38,37,7,4,34,19,22,23],
   [2,15,0,1,16,31,32,17,18,33,30,40,41,3,8,9,10,11,14,44,29,26,25,24,21,20,27,28,43,13,12,5,6,7,4,42,35,36,39,38,37,34,19,22,23]]

private def expand (half : List Nat) : List Nat :=
  half.flatMap fun cell =>
    let row := cell/halfWidth
    let column := cell%halfWidth
    let a := row*width + column
    let b := row*width + width-1-column
    if (row+column) % 2 == 1 then [a,b] else [b,a]

def witnesses : List (List Nat) := halfWitnesses.map expand

private def noncrossingPage : List (Nat × Nat) → Bool
  | [] => true
  | (a,b) :: rest =>
    rest.all (fun (c,d) => !(a < c && c < b && b < d || c < a && a < d && d < b)) &&
      noncrossingPage rest

private def validFor (size : Nat) (edges : List (Nat × Nat × Nat)) (stack : List Nat) : Bool :=
  let domain := List.range size
  let ranks := (domain.map stack.idxOf).toArray
  let ranked := edges.map fun (a,b,page) => (ranks[a]!,ranks[b]!,page)
  stack.length == size &&
    domain.all (fun v => stack.count v == 1) &&
    ranked.all (fun (a,b,_) => a < b) &&
    (List.range 4).all (fun page =>
      noncrossingPage (ranked.filterMap fun (a,b,p) =>
        if page == p then some (a,b) else none))

/-- Direct check of permutation, all crease arrows, and all crease pairs
on each page. -/
def rankValid (stack : List Nat) : Bool := validFor (3*width) directed stack

private def inHalf (mirrored : Bool) (cell : Nat) : Bool :=
  (decide (halfWidth ≤ cell % width) : Bool) == mirrored

private def halfId (mirrored : Bool) (cell : Nat) : Nat :=
  cell/width*halfWidth +
    (if mirrored then width-1-cell%width else cell%width)

private def halfEdges (mirrored : Bool) : List (Nat × Nat × Nat) :=
  directed.filterMap fun (a,b,page) =>
    if inHalf mirrored a && inHalf mirrored b then
      some (halfId mirrored a,halfId mirrored b,page)
    else none

def projection (mirrored : Bool) (stack : List Nat) : List Nat :=
  (stack.filter (inHalf mirrored)).map (halfId mirrored)

private def exposedRight (mirrored : Bool) (stack : List Nat) : Bool :=
  let rank := stack.idxOf
  let boundary := [14,44,29].map rank
  (boundary.zip boundary.tail).all (fun (a,b) => a < b) &&
    boundary.all (fun x => (halfEdges mirrored).all fun (a,b,page) =>
      page != 0 || !(rank a < x && x < rank b))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
/-- Each mirrored full stack projects to its recorded half on both sides.
In the right projection column numbers are reflected back to the half's
local coordinates. Both private crease sets validate the projected order. -/
theorem half_projections_valid :
    (halfWitnesses.zip witnesses).all (fun (half,full) =>
      projection false full == half && projection true full == half &&
      validFor (3*halfWidth) (halfEdges false) half &&
      validFor (3*halfWidth) (halfEdges true) half) = true := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- In the local half coordinates, the right boundary has order A,C,B and
no private H0 edge contains any of its three ranks. For the mirrored
piece these same cells lie on its physical left boundary. -/
theorem half_boundary_exposed :
    halfWitnesses.all (fun half => exposedRight false half && exposedRight true half) = true := by
  decide

private def read (stack : List Nat) (columns : List Nat) : Nat :=
  columns.foldl (fun acc j =>
    2*acc + (decide (stack.idxOf j < stack.idxOf (2*width+j)) : Bool).toNat) 0

def readouts (stack : List Nat) : Nat × Nat :=
  (read stack [6,7,10], read stack [23,22,19])

set_option maxRecDepth 20000 in
theorem witness_readouts : witnesses.map readouts = (List.range 7).map (fun b => (b,b)) := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
theorem witnesses_valid : witnesses.all rankValid = true := by
  decide

end MapFolding.CappedMirror
