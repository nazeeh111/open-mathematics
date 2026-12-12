import Kernel
import Counts
import Disagreements
import BinaryRanks
import Inheritance
import Jacobi
import Common

/-! A downstream client. Re-instantiate the theorem without the
abbreviation for the length-111 relaxation. -/
open Legendre

example (a b : ZMod 333 → ℤ) (h : IsPair a b) (i : ZMod 111) (hi : i ≠ 0) :
    corr (project p111 a) i + corr (project p111 b) i = -6 := by
  simpa [hi] using exact111 h i

-- Deliberately use the two affine predicates in the exact group conclusion.
example (a b : ZMod 333 → ℤ) (h : IsPair a b) :
    ∃ H ∈ ([[1], [1,73], [1,10,100], [1,121,322], [1,211,232]] :
       List (List (ZMod 333))),
    ∀ u, (IsUnit u ∧ Multiplier a u ∧ Multiplier b u) ↔ u ∈ H :=
  common_multiplier_groups h

-- State the shift count in terms of the generated binary space for
-- either orientation, with no hypothesis on one row's symmetries.
example (a b : ZMod 333 → ℤ) (h : IsPair a b) (r : Bool) :
    ∃ good : Finset (ZMod 333), 321 ≤ good.card ∧ ∀ s ∈ good,
      Nat.card (Binary.space (Binary.aligned a b r s)) = 2^332 :=
  (Binary.rank_bounds h r).2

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
#print axioms Legendre.center_equiv
#print axioms Legendre.commonModThree
#print axioms Legendre.Fourth.impossible
#print axioms Legendre.Six.noCommonSix
#print axioms Legendre.cover
#print axioms Legendre.common_multiplier_groups
#print axioms Legendre.Binary.mask_eq
#print axioms Legendre.Binary.combination
#print axioms Legendre.Binary.aperiodic
#print axioms Legendre.Binary.inverse
#print axioms Legendre.Binary.span
#print axioms Legendre.Binary.rank_bounds
#print axioms Legendre.Binary.reflection_inherits
