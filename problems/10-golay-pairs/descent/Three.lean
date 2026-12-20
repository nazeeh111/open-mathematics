import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical part of the exclusion of the three-exception reflection. -/

namespace ThreeExceptions
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Counts of diagonal and off-diagonal coefficient matrices before
specializing the independently named delays in L Lᵀ. -/
def counts : ℕ → ℕ × ℕ
  | 0 => (2,0)
  | i + 1 => (2*((counts i).1 + (counts i).2), (counts i).1)

theorem counts_big {r : ℕ} (h : 4 ≤ r) :
    2*((counts r).1 + (counts r).2 + 1) < 4^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [counts, pow_succ]
    change 2*(2*((counts i).1 + (counts i).2) + (counts i).1 + 1) < 4^i * 4
    omega

/-- Distance contribution of one copy each of the two diagonal kinds,
followed by those with magnitude two, K and twice K. -/
def charge (x y : ℚ) (a b c d : ℕ) : ℚ :=
  a*(1+x+y+x*y) + b*(2*(x+y+x*y)) +
  c*(x+y+1-x*y) + d*(2*(x+y+x*y)) + 2

theorem cost_two (x y : ℚ) :
    charge x y 4 2 4 0 < 4^2 * (1+x^2+y^2) := by
  have dif : 4^2 * (1+x^2+y^2) - charge x y 4 2 4 0 =
      9*(x-y)^2 + ((7*(x+y)-6)^2 + 6)/7 := by
    unfold charge
    push_cast
    ring
  exact sub_pos.mp (by rw [dif]; linarith [sq_nonneg (x-y),sq_nonneg (7*(x+y)-6)])

theorem cost_three (x y : ℚ) :
    charge x y 8 8 8 4 < 4^3 * (1+x^2+y^2) := by
  have dif : 4^3 * (1+x^2+y^2) - charge x y 8 8 8 4 =
      38*(x-y)^2 + ((26*(x+y)-20)^2 + 796)/26 := by
    unfold charge
    push_cast
    ring
  exact sub_pos.mp (by rw [dif]; linarith [sq_nonneg (x-y),sq_nonneg (26*(x+y)-20)])

/-- The two exterior endpoint bounds when r = 1. -/
theorem terminal_bounds (y : ℚ) :
    (2:ℚ) * 5 * 3 * 2 < 2^5 * (5/4) * (25/16) * (1+y^2) ∧
    (2:ℚ) * 5 * 2 + 1 < 25 * (1+y^2) := by
  constructor <;> linarith [sq_nonneg y]

#print axioms counts_big
#print axioms cost_two
#print axioms cost_three
#print axioms terminal_bounds
end ThreeExceptions
