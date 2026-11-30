import Lean

/- Finite exact-arithmetic audit of the 14-point chronological placing obstruction.
   Run from the lean directory. The elaborator embeds only the input coordinates
   and declared boundary. The kernel checks the computations below. -/
open Lean

namespace CapObstruction14

private def readField [FromJson α] (field : String) : IO α := do
  let raw ← IO.FS.readFile "../hard-search/chronology14.json"
  let json ← IO.ofExcept (Json.parse raw)
  IO.ofExcept (json.getObjValAs? α field)

elab "readCap14Vertices%" : term => do
  let vertices : List (List Int) ← readField "vertices"
  pure (toExpr vertices)

elab "readCap14Facets%" : term => do
  let facets : List (List Nat) ← readField "facets"
  pure (toExpr facets)

def vertices : List (List Int) := readCap14Vertices%
def facets : List (List Nat) := readCap14Facets%
def labels : List Nat := List.range 14
def axes : List Nat := List.range 6
def tips : List Nat := List.range' 6 8

private def subsets (k : Nat) (xs : List Nat) : List (List Nat) :=
  match xs with
  | [] => if k == 0 then [[]] else []
  | x :: rest =>
    match k with
    | 0 => [[]]
    | k+1 => ((subsets k rest).map (x :: ·)) ++ subsets (k+1) rest
termination_by structural xs

structure Plane where
  x : Int
  y : Int
  z : Int
  offset : Int

private def point (i : Nat) : List Int := vertices[i]?.getD []

def plane (face : List Nat) : Plane :=
  match face.map point with
  | [[a, b, c], [d, e, f], [g, h, j]] =>
    let x := (e-b)*(j-c)-(f-c)*(h-b)
    let y := (f-c)*(g-a)-(d-a)*(j-c)
    let z := (d-a)*(h-b)-(e-b)*(g-a)
    ⟨x, y, z, -(x*a+y*b+z*c)⟩
  | _ => ⟨0, 0, 0, 0⟩

def side (p : Plane) (i : Nat) : Int :=
  match point i with
  | [x, y, z] => p.x*x + p.y*y + p.z*z + p.offset
  | _ => 0

def noncoplanar : List Nat → Bool
  | [a, b, c, d] => side (plane [a, b, c]) d != 0
  | _ => false

def supports (face : List Nat) : Bool :=
  let p := plane face
  let others := labels.filter (fun i => !face.contains i)
  others.all (fun i => side p i > 0) || others.all (fun i => side p i < 0)

/-- In strictly general position the visible facets after deletion are exactly
    the triples that put the deleted point and all other survivors on opposite sides. -/
def visible (set : List Nat) (deleted : Nat) : List (List Nat) :=
  let survivors := set.filter (· != deleted)
  (subsets 3 survivors).filter fun face =>
    let p := plane face
    let s := side p deleted
    if s > 0 then
      survivors.all fun i => face.contains i || decide (side p i < 0)
    else if s < 0 then
      survivors.all fun i => face.contains i || decide (side p i > 0)
    else
      false

def dualDegrees (cap : List (List Nat)) : List Nat :=
  cap.map fun f => (cap.filter fun g => (f.filter g.contains).length == 2).length

def degreeCounts (degrees : List Nat) : List Nat :=
  (List.range 4).map fun degree => (degrees.filter (· == degree)).length

def axisBranches (v : Nat) : Bool :=
  let degrees := dualDegrees (visible labels v)
  degrees.length == 6 && degreeCounts degrees == [0, 4, 0, 2]

/-- The single triangle opposite a tip is the transition face fixed for the
    preceding cap. Its three vertices exhaust the candidates for that cap's
    apex, since the cell meeting the transition face must contain the apex. -/
def tipBranches (tip : Nat) : Bool :=
  match visible labels tip with
  | [base] =>
    base.length == 3 && base.all axes.contains &&
      base.all (fun v =>
        let degrees := dualDegrees (visible (labels.filter (· != tip)) v)
        degrees.length == 5 && degreeCounts degrees == [0, 3, 1, 1])
  | _ => false

def tipBases : List (List Nat) :=
  [[0, 2, 4], [0, 2, 5], [0, 3, 4], [0, 3, 5],
   [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5]]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem input_shape :
    vertices.length = 14 ∧ vertices.all (fun p => p.length == 3) = true := by decide +kernel

theorem all_quadruples_noncoplanar :
    (subsets 4 labels).length = 1001 ∧ (subsets 4 labels).all noncoplanar = true :=
  by decide +kernel

theorem boundary_matches_supporting_triples :
    let support := (subsets 3 labels).filter supports
    support.length = 24 ∧ support.all facets.contains = true ∧
      facets.length = 24 ∧ facets.all support.contains = true := by decide +kernel

theorem all_six_axis_caps_branch : axes.all axisBranches = true := by decide +kernel

theorem all_eight_tip_caps_are_singletons :
    tips.map (visible labels) = tipBases.map (fun base => [base]) := by decide +kernel

theorem all_twenty_four_caps_below_tips_branch :
    tips.all tipBranches = true := by decide +kernel

end CapObstruction14

#print axioms CapObstruction14.input_shape
#print axioms CapObstruction14.all_quadruples_noncoplanar
#print axioms CapObstruction14.boundary_matches_supporting_triples
#print axioms CapObstruction14.all_six_axis_caps_branch
#print axioms CapObstruction14.all_eight_tip_caps_are_singletons
#print axioms CapObstruction14.all_twenty_four_caps_below_tips_branch
