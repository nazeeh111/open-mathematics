import Std

/- The ten labels in order are u, A, B, C, D, v, w, x, L, H.
All coordinates of the rational example are multiplied by fourteen. -/
namespace TwoCuts

abbrev Point := Int × Int × Int
abbrev Cell := List Nat

def points : List Point :=
  [(0,0,0),(0,0,7),(70,0,7),(70,70,7),(0,70,7),
   (98,42,14),(70,98,14),(42,70,14),(0,-10,2),(30,20,2)]

def cone : List Cell :=
  [[0,1,2,5],[0,2,3,5],[0,3,4,6],[0,1,4,7],[0,3,5,6],
   [0,4,6,7],[0,1,5,7],[0,5,6,7],[0,1,2,8],[0,2,3,9]]

def cycle : List Cell :=
  [[0,1,5,8],[1,2,5,8],[0,2,5,8],[0,2,5,9],[2,3,5,9],
   [0,3,5,9],[0,3,5,6],[0,3,4,6],[0,4,6,7],[0,1,4,7],
   [0,1,6,7],[1,5,6,7],[0,1,5,6]]

def difference (x y : Point) : Point :=
  (x.1-y.1, x.2.1-y.2.1, x.2.2-y.2.2)

def volume (cell : Cell) : Int :=
  let a := points[cell[0]!]!
  let (x,y,z) := difference points[cell[1]!]! a
  let (u,v,w) := difference points[cell[2]!]! a
  let (r,s,t) := difference points[cell[3]!]! a
  x*(v*t-w*s) - y*(u*t-w*r) + z*(u*s-v*r)

def valid (cell : Cell) : Bool :=
  cell.length == 4 && cell.all (· < points.length) &&
  cell.eraseDups.length == 4 && volume cell != 0

def adjacent (x y : Cell) : Bool :=
  (x.filter (fun i => y.contains i)).length == 3

def cycleTest (w : List Cell) : Bool :=
  w.all valid && (w.zip (w.drop 1 ++ w.take 1)).all (fun e => adjacent e.1 e.2)

theorem pathAndClosingEdge :
    cycle.length = 13 ∧ cycle.Nodup ∧ cycleTest cycle = true := by decide

theorem volumes :
    cycle.map volume = [-6860,-9800,8820,-8820,-9800,6860,-35672,20580,
      -21952,-20580,5488,16464,46648] ∧
    (cycle.map (fun t => (volume t).natAbs)).sum = 218344 ∧
    (cone.map (fun t => (volume t).natAbs)).sum = 218344 := by decide

/-- Oriented face coefficients, with the common sign convention that the
    face opposite the first entry of a positive cell has coefficient +1. -/
def faces (c : Cell) : List (Cell × Int) :=
  let s : Int := if 0 < volume c then 1 else -1
  [(c.eraseIdx 0, s), (c.eraseIdx 1, -s),
   (c.eraseIdx 2, s), (c.eraseIdx 3, -s)]

def coefficient (data : List (Cell × Int)) (f : Cell) : Int :=
  (data.map (fun x => if x.1 == f then x.2 else 0)).sum

def compareChains (old new : List Cell) : Bool :=
  let a := old.flatMap faces
  let b := new.flatMap faces
  (a ++ b).all (fun x => coefficient a x.1 == coefficient b x.1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem sameBoundary : compareChains cone cycle = true := by decide

#print axioms pathAndClosingEdge
#print axioms volumes
#print axioms sameBoundary
end TwoCuts
