import Lean

namespace AverageDepth

/-- When each off-spine internal node costs at least one unit and
the total costs less than two units, at most one node is affordable. -/
theorem offSpineCount (count unit total : Nat)
    (lower : count * unit ≤ total) (upper : total < 2 * unit) :
    count ≤ 1 := by
  by_cases h : count ≤ 1
  · exact h
  · have heavy := Nat.mul_le_mul_right unit (show 2 ≤ count by omega)
    omega

/-- An off-spine node that alone costs two units exceeds the budget. -/
theorem offSpineDepth (cost total unit : Nat) (fits : cost ≤ total)
    (budget : total < 2 * unit) : cost < 2 * unit := by omega

end AverageDepth
