import Cubic.BicBasic
import Cubic.Defs

noncomputable section
namespace Cubic
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ}

theorem cost_nonneg (hW : ∀ i j, 0 ≤ W i j) {m n : S → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (d e : ℕ) : 0 ≤ cost W m n d e :=
  Real.rpow_nonneg (bic_nonneg hW hm hn e d) _

theorem cost_swap (hs : ∀ i j, W i j = W j i) (m n : S → ℝ) (d e : ℕ) :
    cost W m n d e = cost W n m e d := by
  unfold cost
  rw [bic_swap hs, mul_comm (d : ℝ)]

end Cubic
