import Std

/-!
# Protected repetitions on three tracks

Each six-port table contains partial matchings. The two boundaries are
0,1,2 and 3,4,5 from top to bottom. Juxtaposition contracts the three
matching ends in the middle. Cycles and unpaired internal ends fail.

A red wheel can use two successive leaf stations only when the column
between them has zero width. The two terms of `zeroRun` therefore append
either one ordinary station or two stations covered by one wheel.
No two selected wheels use the same station.
-/

namespace Protected

set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

abbrev Edge := Nat × Nat
abbrev Route := List Edge
abbrev Table := List Route

def ordered (a b : Nat) : Edge := if a < b then (a,b) else (b,a)
def earlier (x y : Edge) : Bool := decide (6*x.1+x.2 ≤ 6*y.1+y.2)
def addEdge (e : Edge) : Route → Route
  | [] => [e]
  | q :: qs => if earlier e q then e :: q :: qs else q :: addEdge e qs

def normalize (r : Route) : Route :=
  r.foldr (fun e t => addEdge (ordered e.1 e.2) t) []

/-- Sorting key only. Membership and deduplication use the actual edges. -/
def rank (r : Route) : Nat :=
  r.foldl (fun n e => 37*n + 6*e.1 + e.2 + 1) 0

def addRoute (r : Route) : Table → Table
  | [] => [r]
  | x :: xs =>
    if r == x then x :: xs
    else if rank r ≤ rank x then r :: x :: xs
    else x :: addRoute r xs

def canon (t : Table) : Table :=
  t.foldl (fun acc r => addRoute (normalize r) acc) []

def singleColumn : Table :=
  [[(0,2)],[(0,3)],[(1,2)],[(1,3)],[(0,1),(2,3)]]

def wheel : Table :=
  [[(0,1)],[(2,3)],[(0,2),(1,3)]] ++ singleColumn

def optional (x y : Nat) (ts : Table) : Table :=
  ts ++ ts.map (fun t => (x,y) :: t)

def liftTwo (upper : Bool) (ts : Table) : Table :=
  let ports := if upper then [0,3,1,4] else [1,4,2,5]
  let filled := ts.map (fun r => r.map (fun e =>
    (ports[e.1]?.getD 99, ports[e.2]?.getD 99)))
  canon (if upper then optional 2 5 filled else optional 0 3 filled)

def identity : Table := canon (optional 0 3 (optional 1 4 (optional 2 5 [[]])))
def P : Table := liftTwo true singleColumn
def J : Table := liftTwo false singleColumn
def H : Table := liftTwo false wheel

def contract (r : Route) (v : Nat) : Option Route :=
  let neighbors := r.filterMap fun e =>
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none
  match neighbors with
  | [] => some r
  | [a,b] =>
    if a == b then none
    else some ((a,b) :: r.filter (fun e => e.1 != v && e.2 != v))
  | _ => none

def back (x : Nat) : Nat := if x < 3 then x else x-3

def glue (s t : Route) : Option Route := do
  let combined := s ++ t.map (fun e => (e.1+3,e.2+3))
  let out ← [3,4,5].foldlM contract combined
  return out.map (fun e => (back e.1,back e.2))

def mul (a b : Table) : Table :=
  canon (a.flatMap fun s => b.filterMap (glue s))

def R : Table := mul P J

def unitRun : Nat → Table
  | 0 => identity
  | k+1 => mul (unitRun k) R

def zeroRun : Nat → Table
  | 0 => identity
  | 1 => J
  | k+2 => canon (mul (zeroRun (k+1)) J ++ mul (zeroRun k) H)

theorem threeSix : unitRun 6 = unitRun 3 := by decide +kernel
theorem sizes :
    [0,1,2,3,4,5,6].map (fun n => (unitRun n).length) = [8,13,20,22,22,22,22] := by
  decide +kernel

/-- Every later run has period three, starting at length three. -/
theorem period (n : Nat) : unitRun (n+6) = unitRun (n+3) := by
  induction n with
  | zero => exact threeSix
  | succ n h =>
    exact congrArg (fun s => mul s R) h

theorem expandUnit (n : Nat) : unitRun (3*n+3) = unitRun 3 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [show 3*(n+1)+3 = 3*n+6 by omega,period,h]

theorem twoLeaves : zeroRun 2 = H := by decide +kernel
theorem threeLeaves : zeroRun 3 = H := by decide +kernel
theorem stable : canon (mul H J ++ mul H H) = H := by decide +kernel

theorem allLeaves (n : Nat) : zeroRun (n+2) = H ∧ zeroRun (n+3) = H := by
  induction n with
  | zero => exact ⟨twoLeaves, threeLeaves⟩
  | succ n h =>
    constructor
    · exact h.2
    · change zeroRun (n+2+2) = H
      rw [zeroRun,h.1]
      change canon (mul (zeroRun (n+3)) J ++ mul H H) = H
      rw [h.2,stable]

theorem ordinarySubset : (mul (mul J J) J).all (fun r => H.contains r) = true := by
  decide +kernel

/-- Any route used through an untouched triple can span arbitrarily
many further leaves with disjoint wheel replacements. -/
theorem expandZero (n : Nat) (r : Route) (h : r ∈ mul (mul J J) J) :
    r ∈ zeroRun (n+3) := by
  rw [(allLeaves n).2]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ordinarySubset _ h)

end Protected

#print axioms Protected.threeSix
#print axioms Protected.sizes
#print axioms Protected.period
#print axioms Protected.expandUnit
#print axioms Protected.twoLeaves
#print axioms Protected.threeLeaves
#print axioms Protected.stable
#print axioms Protected.allLeaves
#print axioms Protected.ordinarySubset
#print axioms Protected.expandZero
