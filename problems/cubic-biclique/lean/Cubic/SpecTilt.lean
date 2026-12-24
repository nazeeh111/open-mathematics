import Cubic.BicBasic
import Cubic.SpecKernel

/-! Matrix expressions for triangles and wheels under tilted spin measures. -/

noncomputable section
namespace Cubic

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

namespace Spec

lemma normal_symm (h : Normal W μ) : Wᵀ = W := by
  ext i j
  exact h.symm j i

lemma centered_symm (h : Normal W μ) : (centered W)ᵀ = centered W := by
  ext i j
  change 1 - W j i = 1 - W i j
  rw [h.symm j i]

lemma centered_diag (h : Normal W μ) (i : S) : centered W i i ≤ 1 :=
  sub_le_self 1 (h.nonneg i i)

lemma centered_row (h : Normal W μ) (i : S) : ∑ j, μ j * centered W i j = 0 := by
  simp only [centered, of_apply, mul_sub, mul_one, sum_sub_distrib, h.prob, h.row, sub_self]

variable [DecidableEq S]

lemma weighted_centered (W : Matrix S S ℝ) (m : S → ℝ) :
    weighted m W = proj m - weighted m (centered W) := by
  ext i j
  rw [sub_apply, weighted_apply, weighted_apply, proj_apply, centered, of_apply]
  ring

lemma weighted_tilt (h : Normal W μ) (x : S) (T : Matrix S S ℝ) :
    weighted (tilt W μ x) T = rootDiag (W x) * weighted μ T * rootDiag (W x) := by
  ext i j
  rw [weighted_apply, rootDiag, mul_diagonal, diagonal_mul, weighted_apply,
    tilt, tilt, Real.sqrt_mul (h.mass i), Real.sqrt_mul (h.mass j)]
  ring

lemma bic_two_trace (h : Normal W μ) {m : S → ℝ} (hm : ∀ i, 0 ≤ m i) :
    bic W m m 2 2 = trace (weighted m W ^ 4) := by
  rw [weighted_trace_four hm (normal_symm h), bic_succ_left W m m 1 2]
  simp only [bic_one_left, tilt]

lemma wheel_pointwise (h : Normal W μ) (x : S) :
    wheel W μ x ≤ 1 +
      trace ((rootDiag (W x) * weighted μ (centered W) * rootDiag (W x)) ^ 4) := by
  have hm := tilt_nonneg h.nonneg h.mass x
  have hp : ∑ i, tilt W μ x i = 1 := h.row x
  have hT : QuadPos (centered W) := h.psd
  rw [wheel, bic_two_trace h hm, weighted_centered, ← weighted_tilt h,
    ← trace_proj hm hp]
  exact projection_four_le (weighted_pos hT _) (weighted_symm (centered_symm h) _)
    (proj_symm _) (proj_mul_self hm hp)

end Spec

open Spec

/-- A triangle under any probability measure contributes at most one. -/
theorem triangle_upper [DecidableEq S] (h : Normal W μ) {m : S → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hp : ∑ i, m i = 1) :
    (∑ i, m i * ∑ j, m j * ∑ k, m k * W i j * W i k * W j k) ≤ 1 := by
  have hT : QuadPos (centered W) := h.psd
  rw [← weighted_trace_three hm (normal_symm h), weighted_centered, ← trace_proj hm hp]
  exact projection_cube_le (weighted_pos hT _) (weighted_symm (centered_symm h) _)
    (proj_symm _) (proj_mul_self hm hp)

end Cubic
