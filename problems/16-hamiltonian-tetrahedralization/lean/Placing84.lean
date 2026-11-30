import Lean

/- The elaborator embeds the certificate and coordinate lists as closed terms.
   The declarations below check the finite computations by kernel reduction.
   Run Lean from this directory so the fixture paths resolve. -/
open Lean

namespace Placing84

private def readField [FromJson α] (file field : String) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (json.getObjValAs? α field)

elab "readPlacingOrder%" : term => do
  let order : List Nat ← readField "../hard-search/placing-path.json" "placing_order"
  pure (toExpr order)

elab "readPlacingCells%" : term => do
  let cells : List (List Nat) ←
    readField "../hard-search/placing-path.json" "cells_in_path_order"
  pure (toExpr cells)

elab "readPlacingVertices%" : term => do
  let vertices : List (List Int) ← readField "../hard-instance/polytope.json" "vertices"
  pure (toExpr vertices)

elab "readPlacingFacets%" : term => do
  let facets : List (List Nat) ← readField "../hard-instance/polytope.json" "facets"
  pure (toExpr facets)

def order : List Nat := readPlacingOrder%
def cells : List (List Nat) := readPlacingCells%
def vertices : List (List Int) := readPlacingVertices%
def facets : List (List Nat) := readPlacingFacets%

def tet (cell : List Nat) : Bool :=
  cell.length == 4 && decide (cell.Pairwise (· < ·)) &&
    cell.all (· < 84)

def shareTriangle (left right : List Nat) : Bool :=
  (left.filter fun v => right.contains v).length == 3

def consecutiveTriangles (path : List (List Nat)) : Bool :=
  (path.zipWith shareTriangle (path.drop 1)).all id

private def insertSorted (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: tail =>
    if le a b then a :: b :: tail else b :: insertSorted le a tail

private def sort (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: tail => insertSorted le a (sort le tail)

private theorem insertSorted_perm (le : α → α → Bool) (a : α) (xs : List α) :
    (insertSorted le a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b tail ih =>
    simp only [insertSorted]
    split
    · exact .refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b tail)

private theorem sort_perm (le : α → α → Bool) (xs : List α) :
    (sort le xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a tail ih => exact (insertSorted_perm le a _).trans (.cons a ih)

private def cellCode (cell : List Nat) : Nat :=
  cell.foldl (fun code v => code * 84 + v) 0

private def strictlyIncreasing : List Nat → Bool
  | a :: (b :: rest) => decide (a < b) && strictlyIncreasing (b :: rest)
  | _ => true

private theorem pairwise_of_increasing (xs : List Nat) (h : strictlyIncreasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have chain := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, chain⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | ht
      · simpa [he] using h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp chain).1 _ ht)

def distinctCells (path : List (List Nat)) : Bool :=
  strictlyIncreasing (sort (· ≤ ·) (path.map cellCode))

private theorem nodup_of_distinct (path : List (List Nat)) (h : distinctCells path = true) :
    path.Nodup := by
  have sorted := pairwise_of_increasing _ h
  have unique : (sort (· ≤ ·) (path.map cellCode)).Nodup :=
    sorted.imp (fun hlt => Nat.ne_of_lt hlt)
  have mapped := (sort_perm _ _).nodup_iff.mp unique
  exact (List.pairwise_map.mp mapped).imp (fun hne heq => hne (congrArg cellCode heq))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem permutation_of_sorted (sequence : List Nat)
    (sorted : sort (· ≤ ·) sequence = List.range 84) :
    sequence.Perm (List.range 84) := by
  rw [← sorted]
  exact (sort_perm _ _).symm

theorem order_is_permutation : order.Perm (List.range 84) :=
  permutation_of_sorted order (by decide +kernel)

theorem cell_labels_and_length : cells.length = 308 ∧ cells.all tet = true := by decide +kernel

theorem visits_once : cells.Nodup :=
  nodup_of_distinct cells (by decide +kernel)

theorem consecutive_cells_share_triangles : consecutiveTriangles cells = true := by decide +kernel

elab "readCapOrder%" : term => do
  let order : List Nat ← readField "../hard-search/cap-path.json" "placing_order"
  pure (toExpr order)

elab "readCapCells%" : term => do
  let cells : List (List Nat) ← readField "../hard-search/cap-path.json" "cells_in_path_order"
  pure (toExpr cells)

def capOrder : List Nat := readCapOrder%
def capCells : List (List Nat) := readCapCells%

def birthStage (sequence cell : List Nat) : Nat :=
  cell.foldl (fun stage vertex => max stage (sequence.idxOf vertex)) 0

def chronological (sequence : List Nat) (path : List (List Nat)) : Bool :=
  let stages := path.map (birthStage sequence)
  (stages.zipWith (fun a b => decide (a ≤ b)) (stages.drop 1)).all id

theorem cap_order_is_permutation : capOrder.Perm (List.range 84) :=
  permutation_of_sorted capOrder (by decide +kernel)

theorem cap_cell_labels_and_length : capCells.length = 266 ∧ capCells.all tet = true :=
  by decide +kernel

theorem cap_visits_once : capCells.Nodup :=
  nodup_of_distinct capCells (by decide +kernel)

theorem cap_consecutive_cells_share_triangles : consecutiveTriangles capCells = true :=
  by decide +kernel

theorem cap_chronological : chronological capOrder capCells = true := by decide +kernel

/-- The signed determinant of the face with a fourth point. -/
def side (face : List Nat) (i : Nat) : Int :=
  match face.map (vertices[·]!) ++ [vertices[i]!] with
  | [[a, b, c], [d, e, f], [g, h, j], [x, y, z]] =>
    ((e-b)*(j-c)-(f-c)*(h-b))*(x-a) +
    ((f-c)*(g-a)-(d-a)*(j-c))*(y-b) +
    ((d-a)*(h-b)-(e-b)*(g-a))*(z-c)
  | _ => 0

structure Mesh where
  boundary : List (List Nat × Int)
  cells : List (List Nat)

/-- Add a nondegenerate tetrahedron and update the boundary by triangle incidence.
    Each surviving face records the sign on the inward side. -/
def insert (mesh : Mesh) (cell : List Nat) : Option Mesh := do
  let cell := sort (· ≤ ·) cell
  let boundary ← cell.foldlM (init := mesh.boundary) fun boundary v => do
    let face := cell.filter (· != v)
    let inward := side face v
    if inward == 0 then
      none
    else if boundary.any (fun pair => pair.1 == face) then
      some (boundary.filter fun pair => pair.1 != face)
    else
      some ((face, if inward > 0 then 1 else -1) :: boundary)
  some ⟨boundary, cell :: mesh.cells⟩

/-- Cone the new point to all strictly visible boundary triangles. -/
def place (mesh : Mesh) (v : Nat) : Option Mesh := do
  let visible := mesh.boundary.filter fun (face, sign) => sign * side face v < 0
  if visible.isEmpty then
    none
  else
    visible.foldlM (init := mesh) fun mesh (face, _) => insert mesh (v :: face)

def replay (sequence : List Nat) : Option Mesh := do
  let initial ← insert ⟨[], []⟩ (sequence.take 4)
  (sequence.drop 4).foldlM place initial

private def lexLE (left right : List Nat) : Bool :=
  left == right || left.lex right (· < ·)

def checkReplay (sequence : List Nat) (path : List (List Nat)) : Bool :=
  match replay sequence with
  | none => false
  | some mesh =>
    mesh.cells.mergeSort lexLE == path.mergeSort lexLE &&
      (mesh.boundary.map Prod.fst).mergeSort lexLE ==
        (facets.map (sort (· ≤ ·))).mergeSort lexLE

/- Execute both exact determinant replays as a separate integration check.
   The theorems above cover the discrete certificate properties. -/
#eval do
  for (sequence, path) in [(order, cells), (capOrder, capCells)] do
    unless checkReplay sequence path do
      throw (IO.userError s!"placing replay disagrees with {path.length}-cell certificate")
    IO.println s!"Exact placing replay matches all {path.length} cells and the boundary."

end Placing84

#print axioms Placing84.order_is_permutation
#print axioms Placing84.cell_labels_and_length
#print axioms Placing84.visits_once
#print axioms Placing84.consecutive_cells_share_triangles
#print axioms Placing84.cap_order_is_permutation
#print axioms Placing84.cap_cell_labels_and_length
#print axioms Placing84.cap_visits_once
#print axioms Placing84.cap_consecutive_cells_share_triangles
#print axioms Placing84.cap_chronological
