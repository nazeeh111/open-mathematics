import Lean

namespace Lookahead

/-- On a fresh fair memory answer the sum of the two squared signed
bias numerators exceeds twice the original square by two. -/
theorem freshStep (z : Int) :
    (z+1)*(z+1) + (z-1)*(z-1) = 2*(z*z) + 2 := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_one, Int.one_mul]
  omega

/-- Total squared numerator over all length-h independent sign walks. -/
def sumSquares : Nat → Int → Int
  | 0, z => z*z
  | h+1, z => sumSquares h (z+1) + sumSquares h (z-1)

theorem completedWalk (h : Nat) (z : Int) :
    sumSquares h z = (2:Int)^h * (z*z+h) := by
  induction h generalizing z with
  | zero => simp [sumSquares]
  | succ h ih =>
    simp only [sumSquares, ih, ← Int.mul_add, Int.natCast_succ, Int.pow_succ]
    rw [Int.mul_assoc]
    congr 1
    have heq := freshStep z
    omega

end Lookahead
