import RegisterCopy

/-!
Kernel check of finite exposed witness stacks for clause and fanout frames.
Cell IDs are row-major and layer orders run from bottom to top.
-/

namespace MapFolding.ClauseBank

structure Frame where
  width : Nat
  coreWidth : Nat
  labels : String
  coreLabels : String
  columns : List Nat
  boundaryRows : List Nat

private def edges (width : Nat) (labels : String) : List (Nat × Nat × Nat) :=
  let hinges := (List.range (3*width)).flatMap fun a =>
    (if a % width + 1 < width then [(a,a+1,a % width % 2)] else []) ++
    (if a < 2*width then [(a,a+width,2 + a/width % 2)] else [])
  (hinges.zip labels.toList).map fun ((a,b,page), bit) =>
    if (bit == '1') == ((a/width + a%width) % 2 == 1) then (a,b,page) else (b,a,page)

private def lift (frame : Frame) (a : Nat) : Nat :=
  a/frame.coreWidth*frame.width + a%frame.coreWidth + 4

def inheritsCore (frame : Frame) : Prop :=
  (edges frame.width frame.labels).filter (fun (a,b,_) =>
    4 ≤ a % frame.width && a % frame.width < 4+frame.coreWidth &&
    4 ≤ b % frame.width && b % frame.width < 4+frame.coreWidth) =
    (edges frame.coreWidth frame.coreLabels).map (fun (a,b,page) =>
      (lift frame a,lift frame b,page))

private def exposed (rank : Nat → Nat) (creased : List (Nat × Nat × Nat))
    (width : Nat) (rows : List Nat) (column page : Nat) : Bool :=
  let boundary := rows.map fun row => rank (row*width+column)
  (boundary.zip boundary.tail).all (fun (a,b) => a < b) &&
  boundary.all fun x =>
    creased.all fun (a,b,p) => p != page || !(a < x && x < b)

def validExposed (frame : Frame) (stack : List Nat) : Bool :=
  let rank := stack.idxOf
  let creased := (edges frame.width frame.labels).map fun (a,b,p) => (rank a,rank b,p)
  stack.length == 3*frame.width &&
    (List.range (3*frame.width)).all (fun a => stack.count a == 1) &&
    creased.all (fun (a,b,_) => a < b) &&
    creased.all (fun (a,b,p) => creased.all fun (c,d,q) =>
      p != q || !(a < c && c < b && b < d || c < a && a < d && d < b)) &&
    exposed rank creased frame.width frame.boundaryRows 0 1 &&
    exposed rank creased frame.width frame.boundaryRows (frame.width-1) 0

def readout (frame : Frame) (stack : List Nat) : Nat :=
  frame.columns.foldl (fun acc j =>
    2*acc + (decide (stack.idxOf j < stack.idxOf (2*frame.width+j)) : Bool).toNat) 0

def typeTwo : Frame :=
  ⟨13,5,"00101010010100110011110001000001011010010000111100011100100110","0101001101101001000010",[4,5,8],
    [0,2,1]⟩

def typeTwoWitnesses : List (List Nat) :=
  [[0,26,13,14,27,1,6,34,35,7,8,9,12,38,25,22,21,20,17,16,23,24,37,11,10,36,29,30,33,32,31,3,4,5,2,28,15,18,19],
   [0,26,13,14,27,1,6,7,8,9,12,34,35,38,25,22,21,20,17,16,23,24,37,36,29,30,33,11,10,32,31,3,4,5,2,28,15,18,19],
   [0,26,13,14,27,1,6,34,35,7,8,9,12,38,25,22,21,20,17,16,23,24,37,11,10,36,29,30,33,3,4,5,2,32,31,28,15,18,19],
   [0,26,13,14,27,1,6,7,8,9,12,34,35,38,25,22,21,20,17,16,23,24,37,36,29,30,33,11,10,3,4,5,2,32,31,28,15,18,19],
   [0,26,13,14,27,1,6,34,35,7,8,9,12,38,25,22,21,20,17,16,23,24,37,11,10,36,29,3,4,30,33,32,31,5,2,28,15,18,19],
   [0,26,13,14,27,1,6,7,8,9,12,34,35,38,25,22,21,20,17,16,29,3,4,30,23,24,37,36,33,11,10,32,31,5,2,28,15,18,19],
   [0,26,13,14,27,34,35,1,6,7,8,9,12,38,25,22,21,20,17,16,23,24,37,11,10,3,4,5,2,36,29,30,33,32,31,28,15,18,19]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem typeTwo_certificate :
    inheritsCore typeTwo ∧
    typeTwoWitnesses.all (validExposed typeTwo) = true ∧
    typeTwoWitnesses.map (readout typeTwo) = (List.range 8).filter (· != 7) := by
  unfold inheritsCore
  decide

def typeOne : Frame :=
  ⟨13,5,"01011011001100110001101111101101100110011010110011001101001011","0011001100011001110100",[4,5,6],
    [1,2,0]⟩

def typeOneWitnesses : List (List Nat) :=
  [[13,26,0,3,2,1,29,28,27,14,15,30,31,32,4,5,6,7,8,11,10,9,37,36,35,22,23,24,21,34,33,20,19,18,17,16,25,38,12],
   [13,26,0,11,37,36,29,30,31,28,10,3,4,5,2,1,6,7,8,9,27,32,35,22,21,34,33,20,19,14,15,18,17,16,23,24,25,38,12],
   [13,26,0,3,2,1,29,28,27,14,15,30,4,5,31,32,6,7,8,11,10,9,37,36,35,22,23,24,21,34,33,20,19,18,17,16,25,38,12],
   [13,26,0,3,2,1,29,28,27,14,15,30,4,5,6,7,8,11,10,9,37,36,35,22,23,24,21,34,31,32,33,20,19,18,17,16,25,38,12],
   [13,26,0,3,4,11,29,30,37,36,31,28,10,5,2,1,6,7,8,9,27,32,35,22,21,34,33,20,19,14,15,18,23,24,17,16,25,38,12],
   [13,26,0,3,2,1,4,5,29,28,27,30,31,32,6,7,8,11,10,9,37,36,35,22,23,24,21,34,33,20,19,18,17,14,15,16,25,38,12],
   [13,26,0,3,2,1,4,5,6,7,8,11,10,9,37,36,35,22,23,24,21,34,29,28,27,30,31,32,33,20,19,18,17,14,15,16,25,38,12]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem typeOne_certificate :
    inheritsCore typeOne ∧
    typeOneWitnesses.all (validExposed typeOne) = true ∧
    typeOneWitnesses.map (readout typeOne) = (List.range 8).filter (· != 4) := by
  unfold inheritsCore
  decide

def fanout : Frame :=
  ⟨11,3,"1110001100000011110111101011110100001011110111000110","000001010000",
    [4,5,6],[1,2,0]⟩

def fanoutWitnesses : List (List Nat) :=
  [[11,22,23,12,21,32,10,1,2,3,25,26,4,9,31,20,15,14,13,28,6,7,29,18,17,16,19,30,8,5,27,24,0],
   [11,22,6,7,23,12,21,32,10,1,2,3,4,9,25,26,31,20,15,14,13,28,29,18,17,16,19,30,27,24,8,5,0]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem fanout_certificate :
    inheritsCore fanout ∧
    fanoutWitnesses.all (validExposed fanout) = true ∧
    fanoutWitnesses.map (readout fanout) = [2,5] := by
  unfold inheritsCore
  decide

private def coreReadout (order : List Nat) : Nat :=
  [0,1,2].foldl (fun acc j =>
    2*acc + (decide (order.idxOf j < order.idxOf (6+j)) : Bool).toNat) 0

/-- The three-column core's only readouts are 010 and 101 under the
finite LIFO enumeration. -/
theorem fanout_core_states :
    let stacks := MapFolding.RegisterCopy.folds 3 fanout.coreLabels
    let reads := stacks.map coreReadout
    reads.all (fun x => x == 2 || x == 5) = true ∧
    reads.contains 2 = true ∧ reads.contains 5 = true := by
  decide

end MapFolding.ClauseBank
