import Baseline48Data
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

namespace RationalMatrixMultiplication

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The 48-term baseline has the ordinary multiplication tensor over ℚ. -/
theorem baseline48_coefficients :
    ∀ x y z, coefficient baselineU baselineV baselineW x y z = target x y z := by
  native_decide

/-- The explicit baseline computes all rational 4-by-4 matrix products. -/
theorem baseline48_correct (A B : Entries) (z : Index) :
    evaluate baselineU baselineV baselineW A B z =
      ∑ k : Fin 4, A (z.1, k) * B (k, z.2) :=
  evaluate_eq_mul_of_coefficients baselineU baselineV baselineW baseline48_coefficients A B z

#print axioms baseline48_correct

end RationalMatrixMultiplication
