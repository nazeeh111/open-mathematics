import Lean

/- The elaborator translates JSON natural numbers and lists into a closed
   Lean expression. The kernel checks all subsequent propositions by reduction.
   Compile from the lean directory. -/
open Lean

elab "readCycle84%" : term => do
  let input ← IO.FS.readFile "../gluing/cycle.json"
  let parsed ← IO.ofExcept (Json.parse input)
  let cells : List (List Nat) ← IO.ofExcept (fromJson? parsed)
  pure (toExpr cells)

namespace Cycle84

def cells : List (List Nat) := readCycle84%

def tet (a : List Nat) : Bool :=
  a.length == 4 && decide (a.Pairwise (· < ·)) && a.all (· < 84)

def shareTriangle (a b : List Nat) : Bool :=
  (a.filter fun v => b.contains v).length == 3

def closedWalk : List (List Nat) → Bool
  | [] => false
  | a :: rest =>
    ((a :: rest).zipWith shareTriangle (rest ++ [a])).all id

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem vertex_labels_and_length :
    cells.length = 157 ∧ cells.all tet = true := by decide

def distinctCells : List (List Nat) → Bool
  | [] => true
  | a :: rest => !rest.contains a && distinctCells rest

private theorem nodup_of_distinct (xs : List (List Nat)) (h : distinctCells xs = true) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [distinctCells, Bool.and_eq_true, Bool.not_eq_true'] at h
    apply List.nodup_cons.mpr
    exact ⟨by simpa using h.1, ih h.2⟩

theorem visits_once : cells.Nodup :=
  nodup_of_distinct cells (by decide)

theorem closes_through_triangles : closedWalk cells = true := by decide

/- Match the elaborated cells against the published JSON bytes in its recorded
    list spelling, including its trailing line feed. -/
#eval do
  let actual ← IO.FS.readBinFile "../gluing/cycle.json"
  let expected := (toString cells ++ "\n").toUTF8
  if actual.data != expected.data then
    throw (IO.userError "certificate round-trip mismatch")
  IO.println s!"Round-trip matches all {actual.size} JSON bytes."

end Cycle84

#print axioms Cycle84.vertex_labels_and_length
#print axioms Cycle84.visits_once
#print axioms Cycle84.closes_through_triangles
