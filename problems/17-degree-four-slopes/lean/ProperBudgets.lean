import Std

namespace DegreeFourSlopes.ProperBudgets

/-- The old set contains both deleted vertices whenever at least one
of the two new edges is internal to the new set. -/
theorem double_attachment (vertices edges m : Int) (hm : 1 ≤ m)
    (h : 4 ≤ 4 * (vertices + 2) - 2 * (edges + 3 + m)) :
    4 ≤ 4 * vertices - 2 * edges := by omega

theorem triple_attachment (vertices edges : Int)
    (h : 4 ≤ 4 * (vertices + 3) - 2 * (edges + 8)) :
    4 ≤ 4 * vertices - 2 * edges := by omega

/-- For a three-vertex batch there are three edges to the old region
and three edges internal to the batch. -/
theorem triangle_boundary (old : Int) :
    old + 3 * 4 - 2 * (3 + 3) = old := by omega

theorem low_deficit (b c : Nat) (h : 2*b + 4*c = 2) :
    b = 1 ∧ c = 0 := by omega

end DegreeFourSlopes.ProperBudgets

#print axioms DegreeFourSlopes.ProperBudgets.double_attachment
#print axioms DegreeFourSlopes.ProperBudgets.triple_attachment
#print axioms DegreeFourSlopes.ProperBudgets.triangle_boundary
#print axioms DegreeFourSlopes.ProperBudgets.low_deficit
