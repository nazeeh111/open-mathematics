import Std

/-!
Finite register-copy certificate. Cells are row-major IDs, layer orders are
bottom to top, and a label of 0 means mountain. The enumeration uses every
prescribed crease direction and the four noncrossing page stacks.
-/

namespace MapFolding.RegisterCopy

def localLabels := "1010111110111010101010"
def fullLabels := "10101111110000000110111010110111000100101011010"

private def creases (width : Nat) : List (Nat × Nat × Nat) :=
  (List.range (3*width)).flatMap fun a =>
    (if a % width + 1 < width then [(a,a+1,a % width % 2)] else []) ++
    (if a < 2*width then [(a,a+width,2 + a/width % 2)] else [])

private def directions (width : Nat) (labels : String) : List (Nat × Nat) :=
  ((creases width).zip labels.toList).map fun ((a,b,_),bit) =>
    if (bit == '1') == ((a/width + a%width) % 2 == 1) then (a,b) else (b,a)

private structure Input where
  predecessors : Array (List Nat)
  incident : Array (List (Nat × Nat))

private def input (width : Nat) (labels : String) : Input :=
  let cells := List.range (3*width)
  let edges := creases width
  let arrows := directions width labels
  ⟨(cells.map fun v => arrows.filterMap fun (a,b) => if b == v then some a else none).toArray,
   (cells.map fun v => edges.filterMap fun (a,b,page) =>
     if v == a then some (b,page) else if v == b then some (a,page) else none).toArray⟩

private structure State where
  used : Nat
  openPages : Array (List Nat)

-- A page stack stores the expected closing positions, by physical cell ID.
-- At each position there is at most one incident hinge on each page.
private def place (problem : Input) (s : State) (v : Nat) : Option State :=
  let links := problem.incident[v]!
  let seen := s.used.testBit
  if (problem.predecessors[v]!).all seen &&
      links.all (fun (other,page) => !seen other || (s.openPages[page]!).head? == some v)
  then
    let pages := links.foldl (fun stack (other,page) =>
      let prior := stack[page]!
      stack.set! page (if seen other then prior.tail else other :: prior)) s.openPages
    some ⟨s.used + 2^v, pages⟩
  else none

private def enumerate (problem : Input) : Nat → State → List Nat → List (List Nat)
  | 0, _, _ => [[]]
  | depth+1, s, remaining =>
    remaining.flatMap fun v =>
      match place problem s v with
      | none => []
      | some t => (enumerate problem depth t (remaining.erase v)).map (v :: ·)

private def Replay (problem : Input) (s : State) (remaining : List Nat) :
    List Nat → Prop
  | [] => True
  | v :: rest => v ∈ remaining ∧ ∃ t, place problem s v = some t ∧
      Replay problem t (remaining.erase v) rest

private theorem enumerate_iff_replay (problem : Input) (depth : Nat) (s : State)
    (remaining stack : List Nat) :
    stack ∈ enumerate problem depth s remaining ↔
      stack.length = depth ∧ Replay problem s remaining stack := by
  induction depth generalizing s remaining stack with
  | zero =>
    cases stack <;> simp [enumerate, Replay]
  | succ depth ih =>
    cases stack with
    | nil =>
      simp only [enumerate, List.mem_flatMap]
      constructor
      · rintro ⟨v, _, mem⟩
        cases h : place problem s v <;> simp [h] at mem
      · simp
    | cons v rest =>
      simp only [enumerate, List.mem_flatMap, List.length_cons, Nat.succ.injEq, Replay]
      constructor
      · rintro ⟨w, available, chosen⟩
        cases h : place problem s w with
        | none => simp [h] at chosen
        | some t =>
          simp only [h, List.mem_map, List.cons.injEq] at chosen
          obtain ⟨tail, generated, rfl, rfl⟩ := chosen
          have agrees := (ih t (remaining.erase w) tail).mp generated
          exact ⟨agrees.1, available, t, h, agrees.2⟩
      · rintro ⟨length, available, t, step, restReplays⟩
        exact ⟨v, available, by
          simp only [step, List.mem_map]
          exact ⟨rest, (ih t (remaining.erase v) rest).mpr ⟨length, restReplays⟩, rfl⟩⟩

def folds (width : Nat) (labels : String) : List (List Nat) :=
  enumerate (input width labels) (3*width) ⟨0, #[[],[],[],[]]⟩ (List.range (3*width))

def localStacks : List (List Nat) :=
  [[3,14,13,8,7,12,11,6,1,0,5,10,2,9,4],
   [3,14,13,8,7,12,11,6,9,4,1,0,5,10,2],
   [3,14,13,8,9,4,7,12,11,6,1,0,5,10,2],
   [3,14,13,8,9,7,12,11,6,1,0,5,10,2,4]]

def readout (order : List Nat) : Bool × Bool :=
  (order.idxOf 0 < order.idxOf 4, order.idxOf 6 < order.idxOf 9)

def fullStacks : List (List Nat) :=
  [[3,6,25,24,23,26,16,13,12,17,27,22,21,28,18,11,1,0,10,8,9,19,29,20,7,2,14,15,5,4],
   [3,6,25,24,23,26,16,13,12,17,27,22,21,28,18,11,1,8,9,0,10,19,29,20,7,2,14,15,5,4],
   [3,6,25,24,23,26,16,13,12,17,27,22,21,28,18,11,14,15,5,4,1,0,10,8,9,19,29,20,7,2],
   [3,6,25,24,23,26,16,13,12,17,27,22,21,28,18,11,14,15,5,4,1,8,9,0,10,19,29,20,7,2],
   [3,6,25,24,23,26,16,13,14,15,5,4,12,17,27,22,21,28,18,11,1,0,10,8,9,19,29,20,7,2],
   [3,6,25,24,23,26,16,13,14,15,5,4,12,17,27,22,21,28,18,11,1,8,9,0,10,19,29,20,7,2],
   [3,6,25,24,23,26,16,13,14,15,12,17,27,22,21,28,18,11,1,0,10,8,9,19,29,20,7,2,5,4],
   [3,6,25,24,23,26,16,13,14,15,12,17,27,22,21,28,18,11,1,8,9,0,10,19,29,20,7,2,5,4]]

private def projectLeft (order : List Nat) : List Nat :=
  (order.filter fun v => v%10 < 5).map fun v => v/10*5 + v%10

private def projectRight (order : List Nat) : List Nat :=
  (order.filter fun v => 5 ≤ v%10).map fun v => v/10*5 + (9-v%10)

def compatibility : List (List Nat) :=
  let full := (folds 10 fullLabels).map fun s => (projectLeft s, projectRight s)
  localStacks.map fun l => localStacks.map fun r => full.count (l,r)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem local_four_states :
    folds 5 localLabels = localStacks ∧
    localStacks.map readout = [(true,true),(false,true),(false,false),(true,false)] := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem full_enumeration : folds 10 fullLabels = fullStacks := by
  decide

/-- The finite search returns eight complete stacks, all with a local
projection from the recorded list on both halves. Their counts are diagonal. -/
theorem exact_copy_counts :
    (folds 10 fullLabels).length = 8 ∧
    ((folds 10 fullLabels).all fun s =>
      localStacks.contains (projectLeft s) && localStacks.contains (projectRight s)) = true ∧
    compatibility = [[2,0,0,0],[0,2,0,0],[0,0,2,0],[0,0,0,2]] := by
  unfold compatibility
  rw [full_enumeration]
  decide

private def rankValid (width : Nat) (labels : String) (stack : List Nat) : Bool :=
  let n := 3*width
  let rank := stack.idxOf
  let intervals := (creases width).map fun (a,b,side) =>
    (min (rank a) (rank b), max (rank a) (rank b), side)
  stack.length == n &&
  (List.range n).all (fun v => stack.count v == 1) &&
  (directions width labels).all (fun (a,b) => rank a < rank b) &&
  intervals.all fun (a,b,side) => intervals.all fun (c,d,other) =>
    side != other || !(a < c && c < b && b < d || c < a && a < d && d < b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
/-- Independently check each exhibited stack by its ranks and all crease
pairs, without relying on the prefix enumeration to certify these witnesses. -/
theorem recorded_stacks_are_valid :
    localStacks.all (rankValid 5 localLabels) = true ∧
    fullStacks.all (rankValid 10 fullLabels) = true := by
  decide

end MapFolding.RegisterCopy
