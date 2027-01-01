import Std

/-!
# Period three in a band of leaves

A route is a partial matching at the two three-port ends of a band.
The left ports are 0, 1, 2 from top to bottom. The right ports are
3, 4, 5 in the same order. Contraction rejects any closed component
and every unmatched internal end. A column `P` covers the upper two
tracks and has a wire on the third. A leaf `J` has the opposite layout.

The two orientations of a protected triple permit arbitrary expansion.
A side with one final leaf has period three from its third leaf.
-/

namespace ForestPeriod

set_option maxRecDepth 16000
set_option maxHeartbeats 22000000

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

/-- Pair the six contacts either as a column then a leaf or in reverse. -/
def pair (forward : Bool) : Table := if forward then mul P J else mul J P

def repeats (forward : Bool) : Nat → Table
  | 0 => identity
  | k+1 => mul (repeats forward k) (pair forward)

/-- A side of length k+1 before its possible last column. -/
def leaves : Nat → Table
  | 0 => J
  | k+1 => mul (leaves k) (pair true)

theorem base (b : Bool) : repeats b 6 = repeats b 3 := by
  cases b <;> decide +kernel

theorem baseLeaf : leaves 5 = leaves 2 := by decide +kernel

theorem periodic (b : Bool) (n : Nat) :
    repeats b (n+6) = repeats b (n+3) := by
  induction n with
  | zero => exact base b
  | succ n h => exact congrArg (fun t => mul t (pair b)) h

theorem expand (b : Bool) (n : Nat) : repeats b (3*n+3) = repeats b 3 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [show 3*(n+1)+3 = 3*n+6 by omega, periodic, h]

theorem leafPeriod (n : Nat) : leaves (n+5) = leaves (n+2) := by
  induction n with
  | zero => exact baseLeaf
  | succ n h => exact congrArg (fun t => mul t (pair true)) h

/-- An unprotected side uses at most five representative lengths. -/
theorem representative (n : Nat) :
    ∃ m : Nat, m < 5 ∧ leaves n = leaves m ∧
       (n < 2 → m = n) ∧ (2 ≤ n → 2 ≤ m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n < 5
    · exact ⟨n,hs,rfl,fun _ => rfl,fun h => h⟩
    · obtain ⟨m,hm,he,_,hpos⟩ := ih (n-3) (by omega)
      have hr : leaves n = leaves (n-3) := by
        simpa only [show n-5+5 = n by omega, show n-5+2 = n-3 by omega]
          using leafPeriod (n-5)
      exact ⟨m,hm,hr.trans he,by omega,by omega⟩

/-- Each side of at least six leaves retains the outer labels and a
protected triple in one of the lengths 6, 7, 8. -/
theorem protectedLength (n : Nat) (h : 6 ≤ n) :
    ∃ m k : Nat, 6 ≤ m ∧ m ≤ 8 ∧ n = m + 3*k ∧
      repeats true (3*k+3) = repeats true 3 ∧
      repeats false (3*k+3) = repeats false 3 := by
  refine ⟨6+(n-6)%3,(n-6)/3,?_,?_,?_,expand true _,expand false _⟩ <;> omega

end ForestPeriod

#print axioms ForestPeriod.base
#print axioms ForestPeriod.baseLeaf
#print axioms ForestPeriod.periodic
#print axioms ForestPeriod.expand
#print axioms ForestPeriod.leafPeriod
#print axioms ForestPeriod.representative
#print axioms ForestPeriod.protectedLength
