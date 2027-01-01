/-!
Finite path substitutions on a five-sided boundary, plus the elementary
rank estimate in the two-insertion family. No geometric assumptions are
used. A path is specified by its endpoints. Old and new boundary labels
are distinct when checking the two-cell extension.
-/
namespace PentagonalInsertions

set_option maxRecDepth 10000

abbrev Pair := Nat × Nat
abbrev Request := List Pair

def ends (a b : Nat) : Pair := (min a b, max a b)

def on (e : Pair) (v : Nat) : Bool := (v == e.1) || (v == e.2)

def has (m : Request) (v : Nat) : Bool := m.any (fun e => on e v)

def other (m : Request) (v : Nat) : Nat :=
  match m.find? (fun e => on e v) with
  | none => v
  | some (a,b) => if v == a then b else a

def ordered (m : Request) : Request :=
  match m with
  | [x,y] => if x.1 ≤ y.1 then m else [y,x]
  | _ => m

def rename (m : Request) (f : Nat → Nat) : Request :=
  ordered (m.map (fun (a,b) => ends (f a) (f b)))

/-- Concatenate at either end of an added path. An already joined
pair of ends would close a component and is forbidden here. -/
def addPath (m : Request) (e : Pair) : Option Request :=
  let (a,b) := e
  if other m a == b then none
  else
    let rest := m.filter (fun d => !(on d a || on d b))
    some (ordered (ends (other m a) (other m b) :: rest))

def pairs (n : Nat) : List Pair :=
  (List.range n).flatMap fun a =>
    (List.range n).filterMap fun b => if a < b then some (a,b) else none

/-- Endpoints are in cyclic order 0,1,2,3,4. With a < b and c < d
and a < c, the allowed configurations are a b c d and a c d b. -/
def pentagon : List Request :=
  ((pairs 5).map (fun e => [e])) ++ ((pairs 5).flatMap fun x =>
    (pairs 5).filterMap fun y =>
      if x.1 < y.1 ∧ (x.2 < y.1 ∨ y.2 < x.2) then some [x,y] else none)

theorem number_of_requests : pentagon.length = 20 := by decide

/-- New contacts 5 and 6 replace 0 and 4. The common contact is 7.
The result gives an inner request and the two paths on the new cells. -/
def liftCorner (target : Request) : Request × Pair × Pair :=
  let swapped := rename target (fun i => if i == 0 then 4 else if i == 4 then 0 else i)
  if has target 0 then
    if has target 4 then (target,(0,5),(4,6))
    else (swapped,(5,7),(4,7))
  else if has target 4 then (swapped,(0,7),(6,7))
  else
    let (a,b) := target.headD (0,0)
    ([(0,a),(b,4)],(0,7),(4,7))

def correctLift (target : Request) : Bool :=
  let (m,x,y) := liftCorner target
  let out := rename target (fun i => if i == 0 then 5 else if i == 4 then 6 else i)
  pentagon.contains m &&
  ([(0,5),(0,7),(5,7)].contains x) &&
  ([(4,6),(4,7),(6,7)].contains y) &&
  ((addPath m x).bind (fun r => addPath r y) == some out)

theorem extend_at_corner : pentagon.all correctLift = true := by decide

/-- Place the pentagon on contacts 1,2,5,4,6 in this order.
The top triangle has contacts 0,3,6. Only 6 is internal. -/
def letter : List Request :=
  pentagon.flatMap fun m =>
    let lower := rename m (fun i => [1,2,5,4,6].getD i 7)
    [(0,3),(0,6),(3,6)].filterMap fun u =>
      if has lower 6 = on u 6 then addPath lower u else none

def expected : List Request :=
  [
    [(0,1)], [(0,1),(2,4)], [(0,1),(2,5)],
    [(0,1),(4,5)], [(0,2)], [(0,2),(4,5)],
    [(0,3),(1,2)], [(0,3),(1,2),(4,5)], [(0,3),(1,4)],
    [(0,3),(1,4),(2,5)], [(0,3),(1,5)], [(0,3),(2,4)],
    [(0,3),(2,5)], [(0,3),(4,5)], [(0,4)],
    [(0,4),(1,2)], [(0,4),(1,5)], [(0,4),(2,5)],
    [(0,5)], [(0,5),(1,2)], [(1,2),(3,4)],
    [(1,2),(3,5)], [(1,3)], [(1,3),(2,4)],
    [(1,3),(2,5)], [(1,3),(4,5)], [(1,5),(3,4)],
    [(2,3)], [(2,3),(4,5)], [(2,5),(3,4)],
    [(3,4)], [(3,5)]
  ]

theorem letter_table :
    letter.length = 32 ∧ expected.length = 32 ∧
    letter.all expected.contains = true ∧ expected.all letter.contains = true := by
  decide

/-- A walk of length at most two can repeat the final vertex.
Levels record distance from the pole capped at three. Ranks are
allowed to jump only at level zero. -/
def step (x y : Nat × Nat) : Prop :=
  x.1 ≤ y.1+1 ∧ y.1 ≤ x.1+1 ∧
  (x.1 = 0 ∨ y.1 = 0 ∨ (x.2 ≤ y.2+2 ∧ y.2 ≤ x.2+2))

theorem two_steps (x v c : Nat × Nat) (hx : x.1 = 3)
    (first : step x v) (second : step v c) :
    x.2 ≤ c.2+4 ∧ c.2 ≤ x.2+4 := by
  unfold step at *
  omega

theorem separated (x y u v c : Nat × Nat)
    (hx : x.1 = 3) (hy : y.1 = 3) (gap : x.2+9 ≤ y.2)
    (a : step x u) (b : step u c) (d : step y v) (e : step v c) : False := by
  have one := two_steps x u c hx a b
  have two := two_steps y v c hy d e
  omega

#print axioms number_of_requests
#print axioms extend_at_corner
#print axioms letter_table
#print axioms two_steps
#print axioms separated

end PentagonalInsertions
