import RegisterCopy

/-!
Exact Boolean relations of finite column-port fixtures. A port bit
is true exactly when the top cell is below the bottom cell in its column.
The finite certificates use the directed LIFO enumeration in RegisterCopy.
-/

namespace MapFolding.ColumnLogic

open MapFolding.RegisterCopy (folds)

def widthFourLabels := "00110010011001010"
def widthFiveLabels := "0011001100011001110100"
def widthSevenLabels := "11011011001110001101101011001011"

def port (width : Nat) (order : List Nat) (column : Nat) : Bool :=
  order.idxOf column < order.idxOf (2*width+column)

private def countBits (width : Nat) (order : List Nat) : Nat :=
  (List.range width).foldl (fun acc column => 2*acc + (port width order column).toNat) 0

private def insertByKey {α : Type} (key : α → Nat) (entry : α) : List α → List α
  | [] => [entry]
  | first :: rest =>
    if key entry < key first then entry :: first :: rest
    else if key entry == key first then first :: rest
    else first :: insertByKey key entry rest

private def canonical {α : Type} (key : α → Nat) (items : List α) : List α :=
  items.foldr (insertByKey key) []

private theorem mem_insertByKey {α : Type} (key : α → Nat)
    (unique : ∀ {a b}, key a = key b → a = b) (entry item : α) (items : List α) :
    item ∈ insertByKey key entry items ↔ item = entry ∨ item ∈ items := by
  induction items with
  | nil => simp [insertByKey]
  | cons first rest ih =>
    by_cases comesFirst : key entry < key first
    · simp [insertByKey, comesFirst]
    · by_cases equal : key entry = key first
      · have same := unique equal
        subst first
        simp [insertByKey]
      · simp [insertByKey, comesFirst, equal, ih, or_left_comm]

private theorem mem_canonical {α : Type} (key : α → Nat)
    (unique : ∀ {a b}, key a = key b → a = b) (item : α) (items : List α) :
    item ∈ canonical key items ↔ item ∈ items := by
  induction items with
  | nil => simp [canonical]
  | cons first rest ih =>
    change item ∈ insertByKey key first (canonical key rest) ↔ item ∈ first :: rest
    rw [mem_insertByKey key unique, ih, List.mem_cons]

/-- Read column bits from left to right as a binary number with a fixed width. -/
def portWords (width : Nat) (labels : String) : List Nat :=
  canonical id ((folds width labels).map (countBits width))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem width_four_relation :
    portWords 4 widthFourLabels = (List.range 16).filter (fun x => x != 6 && x != 9) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
/-- The seven allowed triples are followed by the bits 11. The omitted
triple 100 would give the five-bit number 19. -/
theorem width_five_relation :
    portWords 5 widthFiveLabels =
      ((List.range 8).filter (· != 4)).map (fun x => 4*x+3) := by
  decide

def gatePorts (order : List Nat) : Bool × Bool × Bool :=
  (port 7 order 1, port 7 order 2, port 7 order 6)

private def gateKey : Bool × Bool × Bool → Nat
  | (a,b,c) => 4*a.toNat+2*b.toNat+c.toNat

private theorem gateKey_unique {x y : Bool × Bool × Bool} (equal : gateKey x = gateKey y) :
    x = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [gateKey] at equal ⊢

set_option maxRecDepth 16384 in
set_option maxHeartbeats 58000000 in
/-- A three-port projection. The two inputs are independent, and output
bit 6 is the conjunction of the negation of input 1 with input 2. -/
theorem width_seven_gate :
    canonical gateKey ((folds 7 widthSevenLabels).map gatePorts) =
      [false,true].flatMap (fun a => [false,true].map fun b => (a,b,!a && b)) := by
  decide

theorem gate_readout_iff (a b c : Bool) :
    (∃ stack ∈ folds 7 widthSevenLabels, gatePorts stack = (a,b,c)) ↔
    c = (!a && b) := by
  rw [← List.mem_map, ← mem_canonical gateKey gateKey_unique, width_seven_gate]
  cases a <;> cases b <;> cases c <;> decide

def clauseLabels := "0101001101101001000010"
def compoundLabels := "1101101100110101001100001101101011101001000010110010"

def rightClausePorts (order : List Nat) : Bool × Bool × Bool :=
  (port 5 order 0, port 5 order 1, port 5 order 4)

private def clauseException : Bool × Bool × Bool := (true,true,true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem right_clause_table :
    canonical gateKey ((folds 5 clauseLabels).map rightClausePorts) =
      ([false,true].flatMap fun a => [false,true].flatMap fun b =>
        [false,true].map fun c => (a,b,c)).filter (· != clauseException) := by
  decide

theorem right_clause_forbids_all_true (order : List Nat) (inSearch : order ∈ folds 5 clauseLabels) :
    rightClausePorts order ≠ clauseException := by
  intro eq
  have found : clauseException ∈ (folds 5 clauseLabels).map rightClausePorts :=
    List.mem_map.mpr ⟨order, inSearch, eq⟩
  have inTable := (mem_canonical gateKey gateKey_unique _ _).mpr found
  rw [right_clause_table] at inTable
  simp [clauseException] at inTable

private def fixtureEdges (width : Nat) (labels : String) : List (Nat × Nat × Nat) :=
  let creases := (List.range (3*width)).flatMap fun a =>
    (if a % width + 1 < width then [(a,a+1,a % width % 2)] else []) ++
    (if a < 2*width then [(a,a+width,2 + a/width % 2)] else [])
  (creases.zip labels.toList).map fun ((a,b,side), bit) =>
    if (bit == '1') == ((a/width + a%width) % 2 == 1) then (a,b,side) else (b,a,side)

private def embedded (width offset : Nat) (a : Nat) : Nat :=
  a/width*11 + a%width + offset

/-- Both local directed crease lists, including their pages, are literal
restrictions of the full grid. Their intersection is column 6. -/
theorem compound_restrictions :
    (fixtureEdges 11 compoundLabels).filter (fun (a,b,_) => a%11 < 7 && b%11 < 7) =
      (fixtureEdges 7 widthSevenLabels).map (fun (a,b,side) =>
        (embedded 7 0 a, embedded 7 0 b, side)) ∧
    (fixtureEdges 11 compoundLabels).filter (fun (a,b,_) => 6 ≤ a%11 && 6 ≤ b%11) =
      (fixtureEdges 5 clauseLabels).map (fun (a,b,side) =>
        (embedded 5 6 a, embedded 5 6 b, side)) := by
  decide

private def rankValid (stack : List Nat) : Bool :=
  let n := 33
  let rank := stack.idxOf
  let edges := fixtureEdges 11 compoundLabels
  let intervals := edges.map fun (a,b,side) => (rank a, rank b, side)
  stack.length == n &&
  (List.range n).all (fun v => stack.count v == 1) &&
  intervals.all (fun (a,b,_) => a < b) &&
  intervals.all fun (a,b,p) => intervals.all fun (c,d,q) =>
    p != q || !(a < c && c < b && b < d || c < a && a < d && d < b)

private def compoundReadout (stack : List Nat) : Nat :=
  [1,2,7,10].foldl (fun acc column => 2*acc + (port 11 stack column).toNat) 0

def compoundWitnesses : List (List Nat) :=
  [[8,3,4,5,32,22,27,16,15,26,25,24,23,2,1,12,13,14,11,0,9,10,21,20,17,28,31,30,29,6,7,18,19],
   [3,4,8,9,10,5,22,32,27,16,21,20,17,28,31,30,29,6,7,18,19,15,26,25,24,23,2,1,12,13,14,11,0],
   [3,4,32,8,9,10,5,27,16,21,20,17,28,6,7,31,30,29,18,19,15,26,22,25,24,23,2,1,12,13,14,11,0],
   [3,4,8,9,10,5,22,32,27,16,21,20,17,28,31,6,7,30,29,18,19,15,26,25,24,23,2,1,12,13,14,11,0],
   [8,32,9,10,21,20,22,27,3,4,5,16,15,2,26,25,24,23,1,12,13,14,11,0,17,6,28,31,30,29,7,18,19],
   [8,9,10,22,32,27,3,4,5,16,15,2,26,25,24,23,1,12,13,14,21,11,0,20,17,6,28,31,30,29,7,18,19],
   [22,32,27,3,4,8,9,10,5,16,21,20,17,6,7,28,31,30,29,18,19,15,2,26,25,24,23,1,12,13,14,11,0],
   [8,3,4,5,32,27,16,15,26,25,24,2,1,22,23,12,11,0,13,14,9,10,21,20,17,28,31,30,29,6,7,18,19],
   [3,4,8,9,10,5,32,27,16,21,20,17,28,31,30,29,6,7,18,19,15,26,25,24,2,1,22,23,12,11,0,13,14],
   [3,4,32,8,9,10,5,27,16,21,20,17,28,6,7,31,30,29,18,19,15,26,25,24,2,1,22,23,12,11,0,13,14],
   [3,4,8,9,10,5,32,27,16,21,20,17,28,31,6,7,30,29,18,19,15,26,25,24,2,1,22,23,12,11,0,13,14],
   [8,3,2,1,4,5,32,22,27,16,15,26,25,24,23,12,13,14,11,0,9,10,21,20,17,28,31,30,29,6,7,18,19],
   [3,2,1,4,8,9,10,5,22,32,27,16,21,20,17,28,31,30,29,6,7,18,19,15,26,25,24,23,12,13,14,11,0],
   [3,2,1,4,32,8,9,10,5,27,16,21,20,17,28,6,7,31,30,29,18,19,15,26,22,25,24,23,12,13,14,11,0],
   [3,2,1,4,8,9,10,5,22,32,27,16,21,20,17,28,31,6,7,30,29,18,19,15,26,25,24,23,12,13,14,11,0]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 58000000 in
/-- Direct rank validation proves that all fifteen allowed words occur in
the full assignment. No full-grid enumeration is needed for this theorem. -/
theorem compound_positive :
    compoundWitnesses.all rankValid = true ∧
    compoundWitnesses.map compoundReadout = (List.range 16).filter (· != 7) := by
  decide

/-- For any two legal projected stack orders that agree on the shared
column, the combined readout cannot be 0111. The hypotheses describe
the two local projections, independent of how a full stack was constructed. -/
theorem compound_forbidden_from_projections (left right : List Nat)
    (gate : left ∈ folds 7 widthSevenLabels) (clause : right ∈ folds 5 clauseLabels)
    (sharedColumn : port 7 left 6 = port 5 right 0)
    (first : port 7 left 1 = false) (second : port 7 left 2 = true)
    (third : port 5 right 1 = true) (fourth : port 5 right 4 = true) : False := by
  have logic := (gate_readout_iff (port 7 left 1) (port 7 left 2) (port 7 left 6)).mp
    ⟨left, gate, rfl⟩
  have commonTrue : port 5 right 0 = true := by
    simpa [← sharedColumn, first, second] using logic
  apply right_clause_forbids_all_true right clause
  simp [rightClausePorts, clauseException, commonTrue, third, fourth]

end MapFolding.ColumnLogic
