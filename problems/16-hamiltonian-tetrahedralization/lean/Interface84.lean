import Lean

open Lean

namespace Interface84

private def readField [FromJson α] (file field : String) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (json.getObjValAs? α field)

elab "readInterfacePath%" : term => do
  let cells : List (List Nat) ← readField "../simple/interface84.json" "cells_in_path_order"
  pure (toExpr cells)

elab "readInterfacePoles%" : term => do
  let labels : List Nat ← readField "../simple/interface84.json" "poles"
  pure (toExpr labels)

elab "readInterfaceVertices%" : term => do
  let points : List (List Int) ← readField "../hard-instance/polytope.json" "vertices"
  pure (toExpr points)

elab "readInterfaceFacets%" : term => do
  let faces : List (List Nat) ← readField "../hard-instance/polytope.json" "facets"
  pure (toExpr faces)

def path : List (List Nat) := readInterfacePath%
def poles : List Nat := readInterfacePoles%
def points : List (List Int) := readInterfaceVertices%
def facets : List (List Nat) := readInterfaceFacets%

def isCell (cell : List Nat) : Bool :=
  cell.length == 4 && decide (cell.Pairwise (· < ·)) && cell.all (· < 84)

def shareTriangle (a b : List Nat) : Bool :=
  (a.filter fun v => b.contains v).length == 3

def steps : List (List Nat) → Bool
  | a :: b :: rest => shareTriangle a b && steps (b :: rest)
  | _ => true

private def distinctCells : List (List Nat) → Bool
  | [] => true
  | cell :: rest => !rest.contains cell && distinctCells rest

private theorem nodup_of_distinct (cells : List (List Nat))
    (h : distinctCells cells = true) : cells.Nodup := by
  induction cells with
  | nil => exact List.nodup_nil
  | cons cell rest ih =>
    simp only [distinctCells, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem path_labels_and_length :
    path.length = 175 ∧ path.all isCell = true ∧ poles = [10, 61] := by decide

theorem path_visits_once : path.Nodup := nodup_of_distinct path (by decide)

theorem path_steps_share_triangles : steps path = true := by decide

def hits (a b : Nat) : Bool := path.all fun cell => cell.contains a || cell.contains b

private def firstCell : List Nat := [55, 58, 61, 62]
private def disjointCell : List Nat := [10, 16, 20, 21]

/-- A pair meeting the two disjoint cells must use one label from each.
This finite check tests exactly those sixteen ordered candidates. -/
private def candidatesChecked : Bool :=
  firstCell.all fun a =>
    disjointCell.all fun b => !hits a b || (a == 61 && b == 10)

private theorem candidates_checked : candidatesChecked = true := by decide

private theorem hits_comm (a b : Nat) : hits a b = hits b a := by
  unfold hits
  induction path with
  | nil => rfl
  | cons cell rest ih => simp only [List.all_cons, Bool.or_comm (cell.contains a), ih]

private theorem hits_on_cell {a b : Nat} {cell : List Nat} (h : hits a b = true)
    (hcell : cell ∈ path) : a ∈ cell ∨ b ∈ cell := by
  have := List.all_eq_true.mp h cell hcell
  simpa using this

private theorem checked_pair {a b : Nat}
    (ha : a ∈ firstCell) (hb : b ∈ disjointCell)
    (h : hits a b = true) : a = 61 ∧ b = 10 := by
  have ha' := List.all_eq_true.mp candidates_checked a ha
  have hb' := List.all_eq_true.mp ha' b hb
  simpa [h] using hb'

theorem poles_hit_all_cells : hits 10 61 = true := by decide

theorem only_hitting_pair {a b : Nat} (h : hits a b = true) :
    (a = 10 ∧ b = 61) ∨ (a = 61 ∧ b = 10) := by
  have hfirst := hits_on_cell (cell := firstCell) h (by decide)
  have hdisjoint := hits_on_cell (cell := disjointCell) h (by decide)
  have separate : ∀ x, x ∈ firstCell → x ∉ disjointCell := by
    intro x hx
    simp [firstCell] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  rcases hfirst with ha | hb
  · rcases hdisjoint with ha' | hb'
    · exact False.elim (separate a ha ha')
    · exact Or.inr (checked_pair ha hb' h)
  · rcases hdisjoint with ha' | hb'
    · obtain ⟨hb'', ha''⟩ := checked_pair hb ha' ((hits_comm a b).symm ▸ h)
      exact Or.inl ⟨ha'', hb''⟩
    · exact False.elim (separate b hb hb')

private def determinant (a b c d : List Int) : Int :=
  match a, b, c, d with
  | [a₁, a₂, a₃], [b₁, b₂, b₃], [c₁, c₂, c₃], [d₁, d₂, d₃] =>
    ((b₂-a₂)*(c₃-a₃)-(b₃-a₃)*(c₂-a₂))*(d₁-a₁) +
    ((b₃-a₃)*(c₁-a₁)-(b₁-a₁)*(c₃-a₃))*(d₂-a₂) +
    ((b₁-a₁)*(c₂-a₂)-(b₂-a₂)*(c₁-a₁))*(d₃-a₃)
  | _, _, _, _ => 0

def facetDistance (face : List Nat) (v : Nat) : Nat :=
  match face with
  | [a, b, c] => (determinant points[a]! points[b]! points[c]! points[v]!).natAbs
  | _ => 0

def pathCellNondegenerate (cell : List Nat) : Bool :=
  match cell with
  | [a, b, c, d] => facetDistance [a, b, c] d != 0
  | _ => false

theorem path_cells_nondegenerate : path.all pathCellNondegenerate = true := by decide

def facetOwnedBy10 : List Nat := [1, 29, 26]
def facetOwnedBy61 : List Nat := [13, 20, 16]

theorem opposing_facet_owners :
    facetOwnedBy10 ∈ facets ∧ facetOwnedBy61 ∈ facets ∧
    ([1, 10, 26, 29] : List Nat) ∈ path ∧ ([13, 16, 20, 61] : List Nat) ∈ path := by decide

/-- The facet thresholds d(61)/d(10) lie on opposite sides of one. -/
theorem opposing_ratio_thresholds :
    0 < facetDistance facetOwnedBy10 61 ∧
    facetDistance facetOwnedBy10 61 < facetDistance facetOwnedBy10 10 ∧
    0 < facetDistance facetOwnedBy61 10 ∧
    facetDistance facetOwnedBy61 10 < facetDistance facetOwnedBy61 61 := by decide

/-- The weak facet inequalities already conflict for positive rational ratios,
represented by the integer magnitudes of the two negative lifting heights. -/
theorem no_positive_rational_ratio (w10 w61 : Nat)
    (hw10 : 0 < w10) (hw61 : 0 < w61)
    (h10 : w61 * facetDistance facetOwnedBy10 10 ≤ w10 * facetDistance facetOwnedBy10 61)
    (h61 : w10 * facetDistance facetOwnedBy61 61 ≤ w61 * facetDistance facetOwnedBy61 10) :
    False := by
  obtain ⟨_, less10, _, less61⟩ := opposing_ratio_thresholds
  have hlt10 := Nat.lt_of_le_of_lt h10 (Nat.mul_lt_mul_of_pos_left less10 hw10)
  have hlt61 := Nat.lt_of_le_of_lt h61 (Nat.mul_lt_mul_of_pos_left less61 hw61)
  exact Nat.lt_asymm (Nat.lt_of_mul_lt_mul_right hlt10) (Nat.lt_of_mul_lt_mul_right hlt61)

#print axioms path_labels_and_length
#print axioms path_visits_once
#print axioms path_steps_share_triangles
#print axioms poles_hit_all_cells
#print axioms only_hitting_pair
#print axioms path_cells_nondegenerate
#print axioms opposing_facet_owners
#print axioms opposing_ratio_thresholds
#print axioms no_positive_rational_ratio

end Interface84
