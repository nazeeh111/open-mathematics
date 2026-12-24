import Cubic.Base
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Cubic
variable {S : Type*} [Fintype S]

/-- Contribution of an edge with left degree d and right degree e. -/
noncomputable def cost (W : Matrix S S ℝ) (m n : S → ℝ) (d e : ℕ) : ℝ :=
  bic W m n e d ^ (1 / ((d : ℝ) * e))

end Cubic
