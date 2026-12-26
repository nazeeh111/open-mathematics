import Prophet58.MarginTail

/-! Price a sum of nonnegative hinges by a finite sum. The endpoint
may be the actual upper test point or the right end of the unit interval. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold

structure Curve (q : ℝ) where
  knots : Finset ℝ
  weight : ℝ → ℝ
  span : ∀ s ∈ knots, 0 ≤ s ∧ s ≤ q
  nn : ∀ s ∈ knots, 0 ≤ weight s

namespace Curve
variable {q : ℝ} (a : Curve q)

def H (x : ℝ) := ∑ s ∈ a.knots, a.weight s * hinge s x
def total (i j : ℕ) := ∑ s ∈ a.knots, a.weight s * call i j s q

theorem H_nn (x : ℝ) : 0 ≤ a.H x :=
  Finset.sum_nonneg fun _ h => mul_nonneg (a.nn _ h) (le_max_left _ _)

theorem H_cont : Continuous a.H :=
  continuous_finset_sum a.knots (fun s _ => continuous_const.mul (hinge_cont s))

theorem H_mono : Monotone a.H := by
  intro x y h
  exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (sub_le_sub_right h s)) (a.nn _ hs)

theorem H_convex (p : ℝ) : ConvexOn ℝ (Icc 0 p) a.H := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ b c hb hc u
  simp only [smul_eq_mul,H,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  have h : hinge s (b*x+c*y) ≤ b*hinge s x + c*hinge s y := by
    apply max_le
    · exact add_nonneg (mul_nonneg hb (le_max_left _ _)) (mul_nonneg hc (le_max_left _ _))
    unfold hinge
    linarith only [congrArg (fun z : ℝ => z*s) u,
      mul_le_mul_of_nonneg_left (le_max_right 0 (x-s)) hb,
      mul_le_mul_of_nonneg_left (le_max_right 0 (y-s)) hc]
  linarith only [mul_le_mul_of_nonneg_left h (a.nn _ hs)]

theorem H_total (i j : ℕ) : bill i j q a.H = a.total i j := by
  unfold bill H total
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro s hs
    have z := a.span s hs
    rw [← hinge_bill i j z.1 z.2,bill,
        ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  intro s _
  exact ((density_cont _ _).mul (continuous_const.mul (hinge_cont s))).intervalIntegrable _ _

end Curve
end
end Prophet58.Margin
