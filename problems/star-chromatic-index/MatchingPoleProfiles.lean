import Lean

namespace MatchingPoleProfiles

/-- Each list position specifies an edge ID, endpoints and color. -/
abbrev Graph := List ((Nat × Nat) × Nat)
abbrev Arc := Nat × Nat × Nat -- edge ID, next vertex, color

def arcs (g : Graph) (v : Nat) : List Arc :=
  g.zipIdx.filterMap fun (((u,w),c),i) =>
    if u == v then some (i,w,c) else if w == v then some (i,u,c) else none

def valid (g : Graph) (order : Nat) : Bool :=
  let adj := (List.range order).map (arcs g)
  let ns := fun v => adj.getD v []
  g.all (fun ((u,v),c) => u < order && v < order && u != v && c < 5) &&
    (List.range order).all fun u =>
      (ns u).all fun (i,v,a) =>
        (ns u).all (fun (j,_,b) => i == j || a != b) &&
        (ns v).all fun (_,w,b) => (ns w).all fun (_,x,c) =>
          if u != v && u != w && u != x && v != w && v != x && w != x && a == c then
            (ns x).all fun (_,y,d) => y == v || y == w || y == x || d != b
          else true

def k23 (colors : List Nat) : Graph :=
  ([(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,6),(4,7)] :
      List (Nat × Nat)).zip (colors ++ [0,1,1])

def first := k23 [1,2,3,4,0,2]

def second : Graph :=
  [((10,13),0), ((10,4),1), ((10,9),4),
   ((11,14),1), ((11,5),2), ((11,8),0),
   ((12,15),1), ((12,6),3), ((12,7),2),
   ((0,4),2), ((1,4),4), ((0,5),3), ((2,5),1),
   ((0,6),0), ((3,6),1), ((1,7),0), ((2,7),4),
   ((1,8),3), ((3,8),4), ((2,9),3), ((3,9),2)]

/-- Count edges after a cap along its alternating chain, truncating at 3.
A valid template has no such three-edge continuation. -/
def depth (g : Graph) (port leaf flank : Nat) : Nat := Id.run do
  let some (_,_,cap) := (arcs g leaf).find? (fun (_,w,_) => w == port) | return 3
  if flank == cap then return 0
  let some (_,w,_) := (arcs g port).find? (fun (_,z,c) => z != leaf && c == flank) | return 0
  let some (_,x,_) := (arcs g w).find? (fun (_,z,c) => z != port && c == cap) | return 1
  return if (arcs g x).any (fun (_,z,c) => z != w && c == flank) then 3 else 2

def profile (g : Graph) (ports leaves : List Nat) : List (List Nat) :=
  (ports.zip leaves).map fun (v,l) => (List.range 5).map (depth g v l)

/-- The matching port, followed by the two cyclic ports. -/
def bounds := [[0,1,0,0,2],[1,0,2,0,0],[0,0,1,2,0]]

def bounded (given upper : List (List Nat)) : Bool :=
  given.length == upper.length && (given.zip upper).all fun (a,b) =>
    a.length == b.length && (a.zip b).all fun (x,y) => x <= y

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_certificate :
    valid first 8 = true ∧ profile first [2,3,4] [5,6,7] = bounds := by decide +kernel

theorem second_certificate :
    valid second 16 = true ∧ bounded (profile second [10,11,12] [13,14,15]) bounds = true := by
  decide +kernel

/-- An alternating path through the new seam has length one plus the arm
lengths. Both ends must use the same flank color. -/
def canJoin (p q : List Nat) : Bool :=
  p.length == q.length && (p.zip q).all fun (a,b) => a+b <= 2

def exceptional : List Graph :=
  [[4,0,2,1,2,3],[3,4,0,1,2,4],[2,0,4,1,4,3],[3,2,0,1,4,2]].map k23

def neighbors : List (List Nat) := [[1,2,3],[0,2,3],[3,0,1],[2,0,1]]

def exceptionalJoins : Bool :=
  let profiles := exceptional.map (fun g => profile g [2,3,4] [5,6,7])
  (List.range 4).all fun v =>
    ((neighbors.getD v []).zipIdx).all fun (w,i) =>
      let j := (neighbors.getD w []).idxOf v
      (i == 0) == (j == 0) &&
        canJoin ((profiles.getD v []).getD i []) ((profiles.getD w []).getD j [])

theorem exceptional_certificate :
    exceptional.all (fun g => valid g 8) = true ∧ exceptionalJoins = true := by decide +kernel

end MatchingPoleProfiles
