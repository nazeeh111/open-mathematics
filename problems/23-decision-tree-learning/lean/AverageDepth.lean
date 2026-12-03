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

namespace AverageDepth

/-- Integer-weighted depth sum of the observations exceeding a cutoff. -/
def tailMass (cut : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w,d) :: xs => (if cut < d then w else 0) + tailMass cut xs

def work : List (Nat × Nat) → Nat
  | [] => 0
  | (w,d) :: xs => d*w + work xs

/-- A weighted truncation bound, with arbitrary finite multiplicities.
Instantiating weights by cube point counts requires no rounding. -/
theorem weightedTruncation (cut : Nat) (xs : List (Nat × Nat)) :
    cut * tailMass cut xs ≤ work xs := by
  induction xs with
  | nil => simp [tailMass, work]
  | cons a xs ih =>
    rcases a with ⟨w,d⟩
    by_cases h : cut < d
    · simpa [tailMass, work, h, Nat.mul_add] using
        Nat.add_le_add (Nat.mul_le_mul_right w (Nat.le_of_lt h)) ih
    · simp [tailMass, work, h]
      omega

end AverageDepth
