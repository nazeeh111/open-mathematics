import Std

/-!
# Local histories on four people per side and the change-of-cut tables

This standalone Lean 4.33.1 file uses no generated local histories. In a
two-unit group, the men and their current women start with labels 0,...,3.
Each side has the groups 01 and 23. The previous marks forbid all new
within-group pairs. The eight possible cross edges leave room for at
most four events. Both the traversal and the table checks reduce inside
the kernel.

The word is stored in reverse order. The number of incomparable pairs
is calculated from lines, by propagating the union of earlier supports.
-/
namespace IrvingLeather.Changes

set_option maxHeartbeats 0
set_option maxRecDepth 20000

abbrev Cycle := List Nat
abbrev Edge := Nat × Nat

def men := [0,1,2,3]

/-- Every list without repeats from the given pool, to the given depth. -/
def tails : Nat → List Nat → List Cycle
  | 0, _ => [[]]
  | k+1, xs => [] :: xs.flatMap fun i =>
      (tails k (xs.erase i)).map (i :: ·)

/-- Writing the least man first removes cyclic shifts. -/
def cycles : List Cycle := men.flatMap fun i =>
  ((tails 3 (men.filter (i < ·))).filter (!·.isEmpty)).map (i :: ·)

structure Node where
  current : List Nat := men
  used : List Edge := []
  word : List Cycle := []

def next (p : Node) (c : Cycle) : Option Node := do
  let a := (c.zip (c.drop 1 ++ c.take 1)).map fun (i,j) => (i,p.current[j]!)
  guard (a.all fun (i,w) => (i/2 != w/2) && !(p.used.contains (i,w)))
  let new := men.map fun i => (a.lookup i).getD (p.current[i]!)
  return ⟨new,a ++ p.used,c :: p.word⟩

def children (p : Node) : List Node := cycles.filterMap (next p)

def search : Nat → Node → List Node
  | 0, p => [p]
  | k+1, p => p :: (children p).flatMap (search k)

def nodes := search 4 {}

def incomparable (c : Cycle) : List Cycle → Nat
  | [] => 0
  | a :: rest =>
    if a.any (c.contains ·) then incomparable (a ++ c) rest
    else 1 + incomparable c rest

def pairs : List Cycle → Nat
  | [] => 0
  | c :: rest => incomparable c rest + pairs rest

abbrev Row := Nat × Nat × Nat

def row (p : Node) : Row := (p.word.length, p.used.length, pairs p.word)
def weight (p : Node) := p.word.length + pairs p.word
def switch (w : Nat) := if w%2 == 0 then w+1 else w-1

def compatible (p q : Node) : Bool :=
  q.used.all fun (i,w) => !(p.used.contains (i,switch w))

/-- Number of events, cost, number of pairs, multiplicity, opposite values. -/
def table : List (Row × Nat × List Nat) := [
  ((0,0,0), 1, [0,1,2,3,4,6]),
  ((1,2,0), 4, [0,1,3]),
  ((1,4,0), 2, [0,1]),
  ((2,4,1), 4, [0,1,3]),
  ((2,5,0), 8, [0]),
  ((2,6,0), 8, [0]),
  ((3,6,1), 8, [0]),
  ((3,7,0), 8, [0]),
  ((3,8,1), 4, [0]),
  ((4,8,2), 8, [0])]

def works (p : Node) : Bool :=
  (p.word.length < 2 || men.all fun i => p.word.any (·.contains i)) &&
  (p.word.length < 4 || (children p).isEmpty) &&
  decide p.current.Nodup && decide p.used.Nodup

def checkRow (data : Row × Nat × List Nat) : Bool :=
  let (r,k,allowed) := data
  let group := nodes.filter fun p => row p == r
  let opp := fun q => group.any fun p => compatible p q
  group.length == k && (nodes.filter opp).all (fun q => allowed.contains (weight q)) &&
    allowed.all fun i => nodes.any fun q => weight q == i && opp q

theorem traversal :
    cycles.length = 20 ∧ cycles.Nodup ∧ nodes.length = 55 ∧
    (nodes.map Node.word).Nodup ∧ nodes.all works = true := by decide +kernel

theorem localRows :
    table.all checkRow = true ∧
    nodes.all (fun p => table.any fun r => r.1 == row p) = true := by
  decide +kernel

/-- Four times the polynomial gap, omitting the zero constant in x.
    The tuples below are coefficients of x, x^2, x^3, x^4. -/
abbrev Coeff := Int × Int × Int × Int

def positive (w : Coeff) : Bool :=
  let (a,b,c,d) := w
  0 < a+b+c+d && 0 ≤ a+2*b+3*c+4*d &&
  0 ≤ b+3*c+6*d && 0 ≤ c+4*d && 0 ≤ d

def B (m : Nat) : Nat :=
  if m < 6 then [1,2,4,8,12,18][m]! else 28*m/3 - (if m<13 then 30 else 31)

def gap (ends excess length : Nat) : Coeff :=
  let n := length+3*ends
  let u := B n-1-n
  let v : Int := (u/2 : Nat)
  let j : Int := ends
  let k : Int := n
  let h : Nat := (length + 4*(ends-1) + (if excess == 2 then 6 else 4))/4
  let a : Int := h
  let b : Int := (3*h/2 : Nat)
  let l : Int := (8*(ends-1)+2*length+excess : Nat)
  let (p,q,r) : Int × Int × Int :=
    if excess == 0 then (3,2,0) else if excess == 1 then (5,4,0) else (4,4,1)
  (16 + 2*l - 4*(k+j),
   24 + 9*l - 4*((u:Int)-v+j*(3+a)+p),
   16 + 8*l - 4*(v+j*(3+b)+q),
    4 + 2*l - 4*(j+r))

def pieces (e : Nat) : Bool :=
  (List.range 23).all (fun i => positive (gap 1 e (i+2))) &&
  (List.range 21).all (fun i => positive (gap 2 e i))

theorem pieceBounds :
    (List.range 3).all pieces = true ∧
    (List.range 28).all (fun i => B i + 1 ≤ B (i+1)) = true ∧ B 28 = 230 := by
  decide +kernel

#print axioms traversal
#print axioms localRows
#print axioms pieceBounds

end IrvingLeather.Changes
