import Prophet58.MarginCurve
import Prophet58.AffineProgram

/-! A positive combination of hinges. Negative slope changes in the
original fee schedule can be omitted when checking upper bounds. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold Affine

structure Menu where
  knots : Finset ℝ
  left : ℝ
  right : ℝ
  weight : ℝ → ℝ
  pos : 0 < left
  last : right < 1
  first : left ∈ knots
  final : right ∈ knots
  span : ∀ s ∈ knots, left ≤ s ∧ s ≤ right
  nn : ∀ s ∈ knots, 0 ≤ weight s

namespace Menu

def B (a : Menu) (x : ℝ) := ∑ s ∈ a.knots, a.weight s * hinge s x

def curve (a : Menu) : Curve a.right where
  knots := a.knots
  weight s := a.weight s*(1-s)
  span s hs := ⟨a.pos.le.trans (a.span s hs).1,(a.span s hs).2⟩
  nn s hs := mul_nonneg (a.nn s hs) (sub_nonneg.mpr ((a.span s hs).2.trans a.last.le))

variable (a : Menu)

theorem order : a.left ≤ a.right := (a.span _ a.final).1

theorem B_zero : a.B a.left = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  simp only [hinge,max_eq_left (sub_nonpos.mpr (a.span _ hs).1),mul_zero]

theorem B_nn (x : ℝ) : 0 ≤ a.B x :=
  Finset.sum_nonneg fun _ h => mul_nonneg (a.nn _ h) (le_max_left _ _)

theorem pays (x : ℝ) : fee a.B x ≤ a.curve.H x := by
  simp only [fee,B,curve,Curve.H]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rcases le_total x s with h|h
  · simp [hinge, max_eq_left (sub_nonpos.mpr h)]
  rw [← mul_assoc,mul_comm (1-x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h 1) (a.nn s hs)) (le_max_left _ _)

end Menu
end
end Prophet58.Margin
