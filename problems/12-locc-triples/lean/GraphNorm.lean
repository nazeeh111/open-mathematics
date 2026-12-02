import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LOCC.GraphNorm

/-- The gap in the imprimitive graph estimate factors into two terms
    involving the positive square root. -/
theorem graph_gap_factor (H t z A : ℝ) (nonnegative : 0 ≤ A) :
    (A - z^2 * H * t) - z * Real.sqrt A * (H - t) =
      (Real.sqrt A - z * H) * (Real.sqrt A + z * t) := by
  calc
    _ = (Real.sqrt A)^2 - z^2 * H * t - z * Real.sqrt A * (H - t) := by
      rw [Real.sq_sqrt nonnegative]
    _ = _ := by ring

/-- The unsquared gap is strict. Only the sign of z*t is needed for the
    second factor, and no upper bound on t is needed here. -/
theorem graph_gap_positive (H t z A : ℝ)
    (nonnegative_product : 0 ≤ z * t) (A_at_least_one : 1 ≤ A)
    (H_bound : z * H < 1) :
    z * Real.sqrt A * (H - t) < A - z^2 * H * t := by
  have sqrt_bound := Real.sqrt_le_sqrt A_at_least_one
  rw [Real.sqrt_one] at sqrt_bound
  have first : 0 < Real.sqrt A - z * H := sub_pos.mpr (H_bound.trans_le sqrt_bound)
  have second : 0 < Real.sqrt A + z * t := by linarith
  have product := mul_pos first second
  rw [← graph_gap_factor H t z A (by linarith : 0 ≤ A)] at product
  exact sub_pos.mp product

/-- In the physical range t≤H both sides are nonnegative, so the strict
    estimate also gives a strict polynomial discriminant inequality. -/
theorem graph_squared_gap_positive (H t z A : ℝ)
    (t_nonnegative : 0 ≤ t) (t_bound : t ≤ H) (z_positive : 0 < z)
    (A_at_least_one : 1 ≤ A) (H_bound : z * H < 1) :
    z^2 * A * (H - t)^2 < (A - z^2 * H * t)^2 := by
  let left := z * Real.sqrt A * (H - t)
  let right := A - z^2 * H * t
  have gap : left < right :=
    graph_gap_positive H t z A (mul_nonneg z_positive.le t_nonnegative)
      A_at_least_one H_bound
  have left_nonnegative : 0 ≤ left :=
    mul_nonneg (mul_nonneg z_positive.le (Real.sqrt_nonneg A)) (sub_nonneg.mpr t_bound)
  have square_gap : left^2 < right^2 := by
    have product := mul_pos (sub_pos.mpr gap) (show 0 < right + left by linarith)
    nlinarith only [product]
  have left_square : left^2 = z^2 * A * (H - t)^2 := by
    dsimp [left]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ A)]
  rwa [left_square] at square_gap

#print axioms graph_gap_factor
#print axioms graph_gap_positive
#print axioms graph_squared_gap_positive

end LOCC.GraphNorm
