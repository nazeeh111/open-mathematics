import Kernel
import Counts
import Jacobi

/-! A downstream client. Re-instantiate the theorem without the
abbreviation for the length-111 relaxation. -/
open Legendre

example (a b : ZMod 333 → ℤ) (h : IsPair a b) (i : ZMod 111) (hi : i ≠ 0) :
    corr (project p111 a) i + corr (project p111 b) i = -6 := by
  simpa [hi] using exact111 h i

#print axioms Legendre.project_corr
#print axioms Legendre.necessary111
#print axioms Legendre.centered
#print axioms Legendre.pair_iff_counts
#print axioms Legendre.no112
#print axioms Legendre.noCommon16
#print axioms Legendre.noCommon127
#print axioms Legendre.Jacobi.weights
#print axioms Legendre.Jacobi.maskTest
#print axioms Legendre.Jacobi.period_three
