import Std

/- The square-based example in cycle-covers.tex. Site labels start at 0.
   Everything in this file is a closed certificate for the displayed coordinates. -/
namespace CoversNine

abbrev Point := Int × Int × Int
abbrev Cell := List Nat

def points : List Point :=
  [(-1,-1,0), (-1,1,0), (1,-1,0), (0,-2,2), (-2,0,2), (0,2,2),
   (1,1,0), (2,0,2), (0,0,3)]

def facets : List Cell :=
  [[0,1,2,6],[0,1,4],[0,2,3],[0,3,4],[1,4,5],[1,5,6],[2,3,7],
   [2,6,7],[3,4,8],[3,7,8],[4,5,8],[5,6,7],[5,7,8]]

def tour : List Cell :=
  [[0,1,3,4],[0,1,3,6],[0,2,3,6],[2,3,6,7],[1,3,6,7],
   [1,5,6,7],[1,3,5,7],[3,5,7,8],[3,4,5,8],[1,3,4,5]]

def difference (x y : Point) : Point :=
  (x.1-y.1, x.2.1-y.2.1, x.2.2-y.2.2)

def det (f : Cell) (fourth : Nat) : Int :=
  let a := points[f[0]!]!
  let (x,y,z) := difference points[f[1]!]! a
  let (u,v,w) := difference points[f[2]!]! a
  let (r,s,t) := difference points[fourth]! a
  x*(v*t-w*s) - y*(u*t-w*r) + z*(u*s-v*r)

def labels := List.range points.length

def triples := labels.flatMap fun a =>
  (labels.filter (a < ·)).flatMap fun b =>
  (labels.filter (b < ·)).map fun c => [a,b,c]

def support (f : Cell) : Bool :=
  labels.all (fun i => 0 ≤ det f i) || labels.all (fun i => det f i ≤ 0)

def reconstructed :=
  ((triples.filter support).map (fun f => labels.filter (fun i => det f i == 0))).eraseDups

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem planeTests : triples.length = 84 ∧ reconstructed.length = 13 ∧
    reconstructed.all facets.contains = true ∧
    facets.all reconstructed.contains = true := by decide +kernel

def nonneighbors (p : Nat) :=
  labels.filter fun v => !(facets.any fun f => f.contains p && f.contains v)

def mixedExtension (p : Nat) (C : List Bool) : Bool :=
  let col := fun i => C[(nonneighbors p).idxOf i]?.getD false
  -- Sites off the nonneighbor list must have color false.
  let bit := fun i => (nonneighbors p).contains i && col i
  facets.all fun f => f.contains p || ((f.any bit) && !(f.all bit))

theorem noApex : ∀ p : Fin 9,
    (nonneighbors p.val).length ≤ 4 ∧
    ∀ a b c d : Bool, mixedExtension p.val [a,b,c,d] = false := by
  decide +kernel

def boundary := [[0,1,6],[0,2,6]] ++ facets.drop 1

def incidence (f : Cell) : Bool :=
  let owners := tour.filter fun c => f.all c.contains
  let signs := owners.map (fun c => det f (c.find? fun i => !f.contains i).get!)
  if boundary.contains f then signs.length == 1 && support f
  else signs.isEmpty || (signs.length == 2 && signs[0]! * signs[1]! < 0)

def vol (c : Cell) := (det c c[3]!).natAbs

def valid (c : Cell) : Bool :=
  c.length == 4 && c.all labels.contains && c.eraseDups.length == 4 && vol c > 0

theorem cycle :
    tour.Nodup ∧ tour.length = 10 ∧ tour.all valid = true ∧
    (tour.zip (tour.drop 1 ++ tour.take 1)).all
      (fun e => (e.1.filter e.2.contains).length == 3) = true ∧
    triples.all incidence = true ∧
    (tour.map vol).sum = 96 ∧
    (boundary.map fun f => (det f 0).natAbs).sum = 96 := by
  decide +kernel

#print axioms planeTests
#print axioms noApex
#print axioms cycle
end CoversNine
