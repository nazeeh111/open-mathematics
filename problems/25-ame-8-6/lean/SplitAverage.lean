import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace AME86.SplitAverage

/-- Evaluation of the two-copy Haar-twirl purity for the AME marginal spectrum. -/
theorem exact_mean :
    (∑ s ∈ Finset.range 9, (Nat.choose 8 s : ℚ) * (16/35)^(8-s) *
      (9/35)^s / 6^(min s (8-s))) = 52046671/12867859375 := by
  decide +kernel

end AME86.SplitAverage

#print axioms AME86.SplitAverage.exact_mean
