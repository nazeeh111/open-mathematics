import Std

namespace BitWitness

/-- Five expensive blocks exceed the two-cycle budget, including the first gate. -/
theorem fiveWindows (count total : Nat) (hcount : 5 ≤ count)
    (hcost : 1 + count * (17 * 512 + 2) ≤ total) :
    43531 ≤ total ∧ 2 * (2 * (20 * 512) + 1) - 2 < total := by
  have h := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (17 * 512 + 2) hcount) 1) hcost
  exact ⟨h, Nat.lt_of_lt_of_le (by decide) h⟩

#print axioms fiveWindows

end BitWitness
