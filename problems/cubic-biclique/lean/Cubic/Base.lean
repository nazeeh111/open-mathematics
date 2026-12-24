import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Basic finite-spin conventions. All measures are unnormalised unless stated. -/
noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S]

/-- Give a vertex the extra weight resulting from a fixed neighbour. -/
noncomputable def tilt (W : Matrix S S ℝ) (m : S → ℝ) (x y : S) : ℝ := m y * W x y

/-- Complete bipartite partition function with a left and b right vertices. -/
noncomputable def bic (W : Matrix S S ℝ) (m n : S → ℝ) (a b : ℕ) : ℝ :=
  ∑ xs : Fin a → S, (∏ i, m (xs i)) * (∑ y, n y * ∏ i, W (xs i) y) ^ b

noncomputable def K (W : Matrix S S ℝ) (μ : S → ℝ) : ℝ := bic W μ μ 3 3

noncomputable def wheel (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) : ℝ :=
  bic W (tilt W μ x) (tilt W μ x) 2 2

/-- Centred interaction, with entries interpreted as a kernel. -/
noncomputable def centered (W : Matrix S S ℝ) : Matrix S S ℝ := Matrix.of fun i j => 1 - W i j

/-- A row-normalised antiferromagnetic kernel with a probability measure. -/
structure Normal (W : Matrix S S ℝ) (μ : S → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ W i j
  symm : ∀ i j, W i j = W j i
  mass : ∀ i, 0 ≤ μ i
  prob : ∑ i, μ i = 1
  row : ∀ i, ∑ j, μ j * W i j = 1
  psd : ∀ f : S → ℝ, 0 ≤ ∑ i, f i * ∑ j, centered W i j * f j

end Cubic
