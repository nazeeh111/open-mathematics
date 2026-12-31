import Std

/-!
Finite routing checks for a triangular cap. A link is a path between two
numbered contacts, and a list of links describes a cover by disjoint paths.
No geometric facts or graph-theoretic conjectures are supplied to Lean.
-/
namespace CapTurns

abbrev Link := Nat × Nat
abbrev Cover := List Link
abbrev Profile := List Cover

def tri : Profile := [[(0,1)],[(1,2)],[(0,2)]]

def X : Profile :=
  [[(0,1)],[(2,3)],[(0,2)],[(1,3)],[(0,3),(1,2)]]
def Y : Profile :=
  [[(0,1)],[(2,3)],[(1,2)],[(0,3)],[(0,1),(2,3)],[(0,3),(1,2)]]
def Z : Profile :=
  [[(2,3)],[(1,2)],[(0,3)],[(0,2)],[(1,3)],[(0,1),(2,3)],[(0,3),(1,2)]]

def A : Profile :=
  [[(0,1)],[(2,3)],[(0,3)],[(1,2)],[(0,2),(1,3)]]
def B : Profile :=
  [[(0,1)],[(2,3)],[(0,2)],[(1,3)],[(0,1),(2,3)],[(0,2),(1,3)]]
def C : Profile :=
  [[(0,2)],[(1,3)],[(0,3)],[(1,2)],[(0,1),(2,3)],[(0,2),(1,3)]]

def touch (u : Nat) (e : Link) := e.1 == u || e.2 == u

def other (u : Nat) (e : Link) := if u == e.1 then e.2 else e.1

/-- Suppress an internal label of degree two. Reject an unpaired incidence
or a closed circuit. A label unused by both children contributes nothing. -/
def join (u : Nat) (es : Cover) : Option Cover :=
  match es.partition (touch u) with
  | ([],v) => some v
  | ([a,b],v) =>
      let x := other u a
      let y := other u b
      if x == y then none else some ((x,y)::v)
  | _ => none

def project (inside : List Nat) (es : Cover) : Option Cover :=
  inside.foldl (fun a v => a.bind (join v)) (some es)

def same (a b : Link) := a == b || a == b.swap

def fits (expected : Cover) (actual : Option Cover) : Bool :=
  match actual with
  | none => false
  | some l => l.length == expected.length && expected.all fun e => l.any (same e)

def relabel (p : Profile) (ids : List Nat) : Profile :=
  p.map fun q => q.map fun e => (ids[e.1]?.getD 99, ids[e.2]?.getD 99)

def pairTest (inside : List Nat) (p q t : Profile) :=
  t.all fun expected => p.any fun a => q.any fun b =>
    fits expected (project inside (a ++ b))

def tripleTest (inside : List Nat) (p q r t : Profile) :=
  t.all fun expected => p.any fun a => q.any fun b => r.any fun c =>
    fits expected (project inside (a ++ b ++ c))

def states : List Profile := [X,Y,Z]
def wide : List Profile := [A,B,C]

def row (p q t : Profile) :=
  pairTest [4,5] (relabel p [0,1,4,5]) (relabel q [4,5,2,3]) t

def column (p q t : Profile) :=
  pairTest [4,5] (relabel p [4,5,2,0]) (relabel q [5,4,1,3]) t

/-- A single column without a split and two elementary triangles. -/
theorem plainColumn :
    pairTest [4] (relabel tri [4,2,0]) (relabel tri [4,1,3]) A = true := by
  decide +kernel

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem serialTable :
    [row A A B, row A B A, row A C C,
     row B A A, row B B B, row B C C,
     row C A C, row C B C, row C C C].all id = true := by
  decide +kernel

theorem columnTable :
    [column X X B, column X Y C, column X Z A,
     column Y X C, column Y Y B, column Y Z A,
     column Z X A, column Z Y A, column Z Z A].all id = true := by
  decide +kernel

/-- The two options for a disk with no exterior split. Spokes numbered
0,1,2 have slots 6,8,10. Only the first may split in this orientation. -/
def zero (a b c : Profile) :=
  tripleTest [6,8,10] (relabel a [0,8,6]) (relabel b [1,10,8])
    (relabel c [2,6,10]) tri

def one (a c : Profile) :=
  tripleTest [6,7,8,10] (relabel a [7,6,0,8]) (relabel tri [1,10,8])
    (relabel c [6,7,10,2]) tri

theorem unsplit : zero tri tri tri = true := by decide +kernel
theorem oneSpoke :
    (states.all fun a => states.all fun c => one a c) = true := by
  decide +kernel

/-- First exterior side split, with the opposite spoke either ordinary
or split. The local labels of X,Y,Z start at the split side. -/
def rim (a t : Profile) :=
  tripleTest [6,8,10] (relabel a [0,1,8,6]) (relabel tri [2,10,8])
    (relabel tri [3,6,10]) t

def both (a b c t : Profile) :=
  tripleTest [6,8,10,11] (relabel a [0,1,8,6]) (relabel b [10,11,8,2])
    (relabel c [11,10,3,6]) t

theorem rimTable : [rim X Y, rim Y X, rim Z X].all id = true := by
  decide +kernel

theorem doubleTable :
    [both X X X X, both X X Y Z, both X X Z Y,
     both X Y X Z, both X Y Y X, both X Y Z Y,
     both X Z X Y, both X Z Y Y, both X Z Z Y,
     both Y X X Y, both Y X Y Z, both Y X Z X,
     both Y Y X Z, both Y Y Y Y, both Y Y Z X,
     both Y Z X X, both Y Z Y X, both Y Z Z X,
     both Z X X X, both Z X Y Z, both Z X Z X,
     both Z Y X Z, both Z Y Y X, both Z Y Z X,
     both Z Z X X, both Z Z Y X, both Z Z Z X].all id = true := by
  decide +kernel

/-- Every accepted output lies on the displayed list. These checks are
local upper bounds only. The mapping from the disk to these expressions
is specified in the paper. -/
def upper (inside : List Nat) (p q r t : Profile) : Bool :=
  p.all fun a => q.all fun b => r.all fun c =>
    match project inside (a ++ b ++ c) with
    | none => true
    | some out => t.any fun u => fits u (some out)

def leaf1 : Profile := [[(0,1)],[(0,2)],[(0,3),(1,2)],[(1,3)],[(2,3)]]
def leaf2 : Profile := [[(0,1),(2,3)],[(0,2)],[(0,3)],[(1,2)],[(1,3)]]
def leaf4 : Profile := [[(0,1)],[(0,2)],[(0,3),(1,2)],[(1,3)],[(2,3)]]

-- Boundary mask 1, spoke mask 0.
def d1 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,3)],[(0,3),(1,2)],[(1,2)],[(2,3)]]
theorem bound1 :
    upper [6,8,10] (relabel leaf1 [0,1,8,6]) (relabel tri [2,10,8])
      (relabel tri [3,6,10]) d1 = true := by
  decide +kernel

-- Boundary mask 3, spoke mask 0.
def d2 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,1),(2,4)],[(0,1),(3,4)],[(0,2)],[(0,3),(1,2)],[(0,4),(1,3)],[(0,4),(2,3)],[(1,2),(3,4)],[(1,4)],[(2,3)],[(3,4)]]
theorem bound2 :
    upper [6,8,10] (relabel d1 [0,1,8,6]) (relabel leaf1 [2,3,10,8])
      (relabel tri [4,6,10]) d2 = true := by
  decide +kernel

-- Boundary mask 5, spoke mask 0.
def d3 : Profile := [[(0,1)],[(0,1),(2,4)],[(0,2),(3,4)],[(0,3),(1,2)],[(0,4)],[(0,4),(1,3)],[(1,2)],[(1,4),(2,3)],[(2,3)],[(3,4)]]
theorem bound3 :
    upper [6,8,10] (relabel leaf1 [0,1,8,6]) (relabel tri [2,10,8])
      (relabel leaf1 [3,4,6,10]) d3 = true := by
  decide +kernel

-- Boundary mask 3, spoke mask 2.
def d4 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,1),(2,4)],[(0,1),(3,4)],[(0,3)],[(0,3),(1,2)],[(0,4),(1,3)],[(0,4),(2,3)],[(1,2)],[(1,2),(3,4)],[(1,3)],[(1,4)],[(1,4),(2,3)],[(2,3)],[(3,4)]]
theorem bound4 :
    upper [6,8,9,10] (relabel d2 [0,1,8,9,6]) (relabel d3 [2,3,10,9,8])
      (relabel tri [4,6,10]) d4 = true := by
  decide +kernel

-- Boundary mask 4, spoke mask 1.
def d5 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,2)],[(0,3)],[(0,3),(1,2)],[(1,3)]]
theorem bound5 :
    upper [6,7,8,10] (relabel leaf4 [0,8,7,6]) (relabel tri [1,10,8])
      (relabel d4 [2,3,6,7,10]) d5 = true := by
  decide +kernel

-- Boundary mask 0, spoke mask 2 (root of D19).
def d6 : Profile := [[(0,1)],[(1,2)]]
theorem bound6 :
    upper [6,8,9,10] (relabel leaf2 [0,8,9,6]) (relabel d5 [1,10,9,8])
      (relabel tri [2,6,10]) d6 = true := by
  decide +kernel

-- Boundary mask 5, spoke mask 0.
def d7 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,1),(2,4)],[(0,1),(3,4)],[(0,2)],[(0,3),(1,2)],[(0,4),(1,3)],[(0,4),(2,3)],[(1,2),(3,4)],[(1,4)],[(2,3)],[(3,4)]]
theorem bound7 :
    upper [6,8,10] (relabel d1 [0,1,8,6]) (relabel tri [2,10,8])
      (relabel leaf1 [3,4,6,10]) d7 = true := by
  decide +kernel

-- Boundary mask 3, spoke mask 0.
def d8 : Profile := [[(0,1)],[(0,1),(2,4)],[(0,2),(3,4)],[(0,3),(1,2)],[(0,4)],[(0,4),(1,3)],[(1,2)],[(1,4),(2,3)],[(2,3)],[(3,4)]]
theorem bound8 :
    upper [6,8,10] (relabel leaf1 [0,1,8,6]) (relabel leaf1 [2,3,10,8])
      (relabel tri [4,6,10]) d8 = true := by
  decide +kernel

-- Boundary mask 5, spoke mask 1.
def d9 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,1),(2,4)],[(0,1),(3,4)],[(0,2)],[(0,2),(3,4)],[(0,3)],[(0,3),(1,2)],[(0,4)],[(0,4),(1,3)],[(0,4),(2,3)],[(1,2),(3,4)],[(1,3)],[(2,3)],[(3,4)]]
theorem bound9 :
    upper [6,7,8,10] (relabel d7 [0,1,8,7,6]) (relabel tri [2,10,8])
      (relabel d8 [3,4,6,7,10]) d9 = true := by
  decide +kernel

-- Boundary mask 2, spoke mask 2.
def d10 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,2)],[(0,3)],[(0,3),(1,2)],[(1,3)]]
theorem bound10 :
    upper [6,8,9,10] (relabel leaf2 [0,8,9,6]) (relabel d9 [1,2,10,9,8])
      (relabel tri [3,6,10]) d10 = true := by
  decide +kernel

-- Boundary mask 0, spoke mask 1.
def d11 : Profile := [[(0,2)],[(1,2)]]
theorem bound11 :
    upper [6,7,8,10] (relabel leaf4 [0,8,7,6]) (relabel tri [1,10,8])
      (relabel d10 [2,6,7,10]) d11 = true := by
  decide +kernel

-- Boundary mask 1, spoke mask 0.
def d12 : Profile := [[(0,1)],[(0,1),(2,3)],[(0,3)],[(1,2)]]
theorem bound12 :
    upper [6,8,10] (relabel leaf1 [0,1,8,6]) (relabel tri [2,10,8])
      (relabel d11 [3,6,10]) d12 = true := by
  decide +kernel

-- Boundary mask 4, spoke mask 0.
def d13 : Profile := [[(0,1),(2,3)],[(0,2)],[(1,3)]]
theorem bound13 :
    upper [6,8,10] (relabel tri [0,8,6]) (relabel tri [1,10,8])
      (relabel d12 [2,3,6,10]) d13 = true := by
  decide +kernel

-- Boundary mask 0, spoke mask 4 (root of D27).
def d14 : Profile := [[(1,2)]]
theorem bound14 :
    upper [6,8,10,11] (relabel tri [0,8,6]) (relabel leaf2 [1,10,11,8])
      (relabel d13 [2,6,11,10]) d14 = true := by
  decide +kernel

-- Boundary mask 3, spoke mask 2.
def d15 : Profile := [[(0,1)],[(0,1),(2,4)],[(0,1),(3,4)],[(0,2)],[(0,2),(3,4)],[(0,3)],[(0,3),(1,2)],[(0,4)],[(0,4),(1,3)],[(0,4),(2,3)],[(1,3)],[(1,4),(2,3)],[(2,3)],[(3,4)]]
theorem bound15 :
    upper [6,8,9,10] (relabel d8 [0,1,8,9,6]) (relabel d3 [2,3,10,9,8])
      (relabel tri [4,6,10]) d15 = true := by
  decide +kernel

-- Boundary mask 1, spoke mask 2.
def d16 : Profile := [[(0,1),(2,3)],[(0,2)],[(0,3)],[(0,3),(1,2)],[(1,2)],[(2,3)]]
theorem bound16 :
    upper [6,8,9,10] (relabel d15 [0,1,8,9,6]) (relabel leaf4 [2,10,9,8])
      (relabel tri [3,6,10]) d16 = true := by
  decide +kernel

-- Boundary mask 0, spoke mask 2.
def d17 : Profile := [[(0,1)]]
theorem bound17 :
    upper [6,8,9,10] (relabel leaf2 [0,8,9,6]) (relabel d13 [1,10,9,8])
      (relabel tri [2,6,10]) d17 = true := by
  decide +kernel

-- Boundary mask 2, spoke mask 0.
def d18 : Profile := [[(1,3)]]
theorem bound18 :
    upper [6,8,10] (relabel tri [0,8,6]) (relabel d16 [1,2,10,8])
      (relabel d17 [3,6,10]) d18 = true := by
  decide +kernel

-- Boundary mask 0, spoke mask 1 (root of D45).
def d19 : Profile := []
theorem bound19 :
    upper [6,7,8,10] (relabel leaf4 [0,8,7,6]) (relabel tri [1,10,8])
      (relabel d18 [2,6,7,10]) d19 = true := by
  decide +kernel

end CapTurns

#print axioms CapTurns.plainColumn
#print axioms CapTurns.serialTable
#print axioms CapTurns.columnTable
#print axioms CapTurns.unsplit
#print axioms CapTurns.oneSpoke
#print axioms CapTurns.rimTable
#print axioms CapTurns.doubleTable
#print axioms CapTurns.bound1
#print axioms CapTurns.bound2
#print axioms CapTurns.bound3
#print axioms CapTurns.bound4
#print axioms CapTurns.bound5
#print axioms CapTurns.bound6
#print axioms CapTurns.bound7
#print axioms CapTurns.bound8
#print axioms CapTurns.bound9
#print axioms CapTurns.bound10
#print axioms CapTurns.bound11
#print axioms CapTurns.bound12
#print axioms CapTurns.bound13
#print axioms CapTurns.bound14
#print axioms CapTurns.bound15
#print axioms CapTurns.bound16
#print axioms CapTurns.bound17
#print axioms CapTurns.bound18
#print axioms CapTurns.bound19
