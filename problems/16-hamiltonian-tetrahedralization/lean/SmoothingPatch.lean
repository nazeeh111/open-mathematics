import Std

namespace SmoothingPatch

abbrev Cell := List Nat
abbrev Patch := List Cell

def common (a b : Cell) : Nat := (a.filter (fun v => b.contains v)).length

def cell (p : Patch) (i : Nat) : Cell := (p[i]?).getD []

/-- A route enters and leaves through the specified interfaces. Cell adjacency
    uses three common vertices for a tetrahedron and two for a triangle. -/
def route (p : Patch) (dim : Nat) (entry exit : Cell) (order : List Nat) : Bool :=
  !order.isEmpty &&
  order.all (fun i => decide (i < p.length)) &&
  entry.all (cell p (order.headD p.length)).contains &&
  exit.all (cell p (order.getLastD p.length)).contains &&
  (order.zip order.tail).all (fun (i,j) => common (cell p i) (cell p j) == dim)

def covers (p : Patch) (orders : List (List Nat)) : Bool :=
  orders.flatten.isPerm (List.range p.length)

def corner (i : Nat) := i % 4
def side (i : Nat) : Cell := [corner i, corner (i+1)]
def hostPort (i : Nat) : Cell := 5 :: side i

/-- Vertices 0 to 3 lie on the rim in order; 4 and 5 are the poles. -/
def ring : Patch := (List.range 4).map (fun i => 4 :: hostPort i)

def around (i : Nat) := [corner i, corner (i+3), corner (i+2), corner (i+1)]

theorem adjacent_contacts : ∀ i : Fin 4,
    (covers ring [around i] && route ring 3 (hostPort i) (hostPort (i+1)) (around i))
      = true := by decide

/-- A four-node spanning path from the owner of side 0 to that of side 2
    must have these two intermediate positions. Neither order works. -/
theorem opposite_contacts_fail : ∀ i j : Fin 4,
    (covers ring [[0,i.val,j.val,2]] &&
      route ring 3 (hostPort 0) (hostPort 2) [0,i.val,j.val,2]) = false := by decide

/-- The common diagonal runs from corner d to corner d+2. -/
def ladder (d : Nat) : Patch :=
  let f := [corner d, corner (d+1), corner (d+2)]
  let g := [corner (d+2), corner (d+3), corner d]
  [5 :: f, 4 :: f, 4 :: g, 5 :: g]

def across (d i : Nat) : List Nat :=
  if (i + 4 - d) % 4 < 2 then [0,1,2,3] else [3,2,1,0]

theorem lower_opposite_contacts : ∀ d : Fin 2, ∀ i : Fin 4,
    (covers (ladder d) [across d i] &&
      route (ladder d) 3 (hostPort i) (hostPort (i+2)) (across d i)) = true := by decide

/-- In the two-vertex patch, the cyclic rim is u,A,v,B = 0,1,2,3;
    the two deleted vertices x,y are 4,5. -/
def doublePatch : Patch :=
  [[4,0,1], [4,1,2], [5,2,3], [5,3,0], [4,5,0], [4,5,2]]

theorem first_pairing :
    (covers doublePatch [[0,4,5,1],[2,3]] &&
      route doublePatch 2 (side 0) (side 1) [0,4,5,1] &&
      route doublePatch 2 (side 2) (side 3) [2,3]) = true := by decide

theorem second_pairing :
    (covers doublePatch [[0,4,3],[1,5,2]] &&
      route doublePatch 2 (side 0) (side 3) [0,4,3] &&
      route doublePatch 2 (side 1) (side 2) [1,5,2]) = true := by decide

#print axioms adjacent_contacts
#print axioms opposite_contacts_fail
#print axioms lower_opposite_contacts
#print axioms first_pairing
#print axioms second_pairing

end SmoothingPatch
