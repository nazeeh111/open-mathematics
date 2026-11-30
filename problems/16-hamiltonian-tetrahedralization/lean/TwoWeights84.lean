import Lean

/- Run from this directory. The elaborator embeds the coordinate, facet and
   path lists as closed Lean terms. -/
open Lean

namespace TwoWeights84

private def readField [FromJson α] (file field : String) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (json.getObjValAs? α field)

elab "readWeightVertices%" : term => do
  let vertices : List (List Int) ← readField "../hard-instance/polytope.json" "vertices"
  pure (toExpr vertices)

elab "readWeightFacets%" : term => do
  let facets : List (List Nat) ← readField "../hard-instance/polytope.json" "facets"
  pure (toExpr facets)

elab "readWeightPath%" : term => do
  let cells : List (List Nat) ← readField "../factors/apex10.json" "cells_in_path_order"
  pure (toExpr cells)

def vertices : List (List Int) := readWeightVertices%
def facets : List (List Nat) := readWeightFacets%
def path : List (List Nat) := readWeightPath%

def height (i : Nat) : Int :=
  if i == 10 then -1000000000 else if i == 61 then -3 else 0

private def determinant (a b c d : List Int) : Int :=
  match a, b, c, d with
  | [a₁, a₂, a₃], [b₁, b₂, b₃], [c₁, c₂, c₃], [d₁, d₂, d₃] =>
    ((b₂-a₂)*(c₃-a₃)-(b₃-a₃)*(c₂-a₂))*(d₁-a₁) +
    ((b₃-a₃)*(c₁-a₁)-(b₁-a₁)*(c₃-a₃))*(d₂-a₂) +
    ((b₁-a₁)*(c₂-a₂)-(b₂-a₂)*(c₁-a₁))*(d₃-a₃)
  | _, _, _, _ => 0

/-- Signed affine determinant, with the four rows indexed by the labels. -/
def volume (a b c d : Nat) : Int :=
  determinant vertices[a]! vertices[b]! vertices[c]! vertices[d]!

def facetDistance (face : List Nat) (i : Nat) : Nat :=
  match face with
  | [a, b, c] => (volume a b c i).natAbs
  | _ => 0

/-- For facets avoiding both poles, a positive gap favors vertex 10
    and a negative gap favors vertex 61. -/
def poleGap (face : List Nat) : Int :=
  height 61 * Int.ofNat (facetDistance face 10) -
    height 10 * Int.ofNat (facetDistance face 61)

def neutralFacets : List (List Nat) :=
  facets.filter fun face => !face.contains 10 && !face.contains 61

def switchedFacets : List (List Nat) :=
  neutralFacets.filter fun face => poleGap face < 0

/-- Check both pole distances, every strict comparison, and the unique switch. -/
def checkAssignments : Bool :=
  facets.length == 164 && neutralFacets.length == 155 &&
    facets.all (fun face =>
      (facetDistance face 10 == 0) == face.contains 10 &&
      (facetDistance face 61 == 0) == face.contains 61) &&
    neutralFacets.all (fun face => poleGap face != 0) &&
    switchedFacets == [[55,58,62]]

private def insertLabel (v : Nat) : List Nat → List Nat
  | [] => [v]
  | u :: tail => if v ≤ u then v :: u :: tail else u :: insertLabel v tail

private def sortLabels (labels : List Nat) : List Nat :=
  labels.foldr insertLabel []

/-- Pair each switched facet with its adjacent facet through pole 61.
    The two pulling cells meet over pole 10 and their shared boundary edge. -/
def switchedPairs : List (List Nat × List Nat) :=
  switchedFacets.flatMap fun face =>
    facets.filterMap fun other =>
      if other.contains 61 && (other.filter face.contains).length == 2 then
        some (face, other)
      else none

def oldCells : List (List Nat) :=
  (facets.filter fun face => !face.contains 10).map (fun face => sortLabels (10 :: face))

/-- Keep the unaffected cones and fill each switched bipyramid with the
    three tetrahedra around the edge joining its opposite vertices. -/
def recovered : List (List Nat) :=
  let removed := switchedPairs.flatMap fun (face, other) =>
    [sortLabels (10 :: face), sortLabels (10 :: other)]
  let added := switchedPairs.flatMap fun (face, other) =>
    let hinge := 10 :: face.filter other.contains
    let poles := [61] ++ face.filter (fun v => !other.contains v)
    hinge.map fun v => sortLabels (poles ++ hinge.filter (· != v))
  (oldCells.filter fun cell => !removed.contains cell) ++ added

private def weighted (weight : Int) (value : Unit → Int) : Int :=
  if weight == 0 then 0 else weight * value ()

/-- Test strict lower support at every other point. Cramer's rule gives the
    plane numerator as the weighted sum of the four row replacements. Its
    affine coefficients can be computed once at the origin and unit vectors. -/
def strictLower (cell : List Nat) : Bool :=
  match cell with
  | [a, b, c, d] =>
    let pa := vertices[a]!
    let pb := vertices[b]!
    let pc := vertices[c]!
    let pd := vertices[d]!
    let wA := height a
    let wB := height b
    let wC := height c
    let wD := height d
    let det := determinant pa pb pc pd
    let plane := fun p =>
      weighted wA (fun _ => determinant p pb pc pd) +
      weighted wB (fun _ => determinant pa p pc pd) +
      weighted wC (fun _ => determinant pa pb p pd) +
      weighted wD (fun _ => determinant pa pb pc p)
    let origin := plane [0,0,0]
    let u := plane [1,0,0] - origin
    let v := plane [0,1,0] - origin
    let w := plane [0,0,1] - origin
    det != 0 && vertices.zipIdx.all (fun (p, i) =>
      cell.contains i || match p with
      | [x,y,z] =>
        let residual := det * height i - (origin + u*x + v*y + w*z)
        if det > 0 then residual > 0 else residual < 0
      | _ => false)
  | _ => false

def validCell (cell : List Nat) : Bool :=
  cell.length == 4 && decide (cell.Pairwise (· < ·)) && cell.all (· < 84)

def consecutiveTriangles (cells : List (List Nat)) : Bool :=
  (cells.zipWith (fun left right => (left.filter right.contains).length == 3)
    (cells.drop 1)).all id

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pole_assignments : checkAssignments = true := by decide +kernel

theorem path_cells :
    (vertices.length == 84 && path.length == 161 && path.all validCell) = true :=
  by decide +kernel

theorem path_order :
    (path.eraseDups.length == 161 && consecutiveTriangles path) = true := by decide +kernel

theorem switched_pair : switchedPairs = [([55,58,62], [62,58,61])] := by decide +kernel

theorem recovered_path :
    (recovered.length == 161 && recovered.all path.contains &&
      path.all recovered.contains) = true := by
  unfold recovered
  rw [switched_pair]
  decide +kernel

theorem path_has_strict_lower_support : path.all strictLower = true := by decide +kernel

theorem removed_cells_fail_strict_lower_support :
    (strictLower [10,55,58,62] || strictLower [10,58,61,62]) = false :=
  by decide +kernel

end TwoWeights84

#print axioms TwoWeights84.pole_assignments
#print axioms TwoWeights84.path_cells
#print axioms TwoWeights84.path_order
#print axioms TwoWeights84.switched_pair
#print axioms TwoWeights84.recovered_path
#print axioms TwoWeights84.path_has_strict_lower_support
#print axioms TwoWeights84.removed_cells_fail_strict_lower_support
