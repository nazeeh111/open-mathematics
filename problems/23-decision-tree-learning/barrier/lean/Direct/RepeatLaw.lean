import Direct.RepeatLaws
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Costs for lists on shrinking sets

All sums range over a finite ground set. A zero weight contributes zero,
also when Lean's total logarithm is used. Natural logarithms measure the
costs. Multiplication by log 2 converts a number of bits to this unit.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

variable {I : Type} [DecidableEq I] [Fintype I]

def losses (s : Finset I) (g : Finset I → ℝ) : ℝ := ∑ y, keep s y * log (g y)

def price (q : Finset I → Finset I → ℝ) (s : Finset I) : ℝ :=
  ∑ y, keep s y * ((y.card : ℝ) * log 3 - log (q y s))

/-- Total cost uses arbitrary masses. Splitting the masses keeps track
of the entropy of the next symbol without further normalization. -/
def cost (w : Finset I → ℝ) : ℝ := ∑ s, w s * price (load w) s

-- Share the generated equation for cost in the two independent uses.
private theorem zero_cost : cost (fun _ : Finset I => 0) = 0 := by
  simp [cost]

end Direct.Repetition.Lists
