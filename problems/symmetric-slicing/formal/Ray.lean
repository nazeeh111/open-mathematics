import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Total variation from a single matched moment on a ray.
Use u=f/c with c the density of the target uniform law and
w=(r/R)^2 with R its boundary radius. The integration measure
in the application includes the factor c r^(d-1). -/

namespace Slicing.Ray

open MeasureTheory Real
noncomputable section

def cost (t : ℝ) : ℝ := t * |log t|
def excess (t w : ℝ) : ℝ := t - if w ≤ 1 then 1 else 0

theorem positive_excess {t : ℝ} (ht : 0 ≤ t) :
    max (t-1) 0 ≤ cost t := by
  have nn := mul_nonneg ht (abs_nonneg (log t))
  unfold cost
  apply max_le _ nn
  by_cases hz : t = 0
  · subst t; norm_num
  have hp : 0 < t := ht.lt_of_ne (Ne.symm hz)
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h ht
  rw [mul_sub, mul_inv_cancel₀ hz] at h'
  linarith only [h', mul_le_mul_of_nonneg_left (le_abs_self (log t)) ht]

theorem low_density {t : ℝ} (ht : 0 ≤ t) (hl : t < 1/2) :
    t ≤ 2 * cost t := by
  by_cases hz : t = 0
  · simp [hz,cost]
  have h := Real.log_le_sub_one_of_pos (ht.lt_of_ne (Ne.symm hz))
  have s : 1 ≤ 2 * |log t| := by
    linarith only [h,hl,neg_le_abs (log t)]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left s ht]

private theorem high_inside {t w : ℝ} (ht : 1/2 ≤ t) (hw : 0 ≤ w) (hb : w ≤ 1) :
    max (t-1) 0 ≤ 2*cost t + w*(t-1) := by
  have hp : 0 < t := by linarith
  have nn : 0 ≤ cost t := mul_nonneg hp.le (abs_nonneg _)
  rcases le_total 1 t with h | h
  · linarith only [nn, positive_excess hp.le, mul_nonneg hw (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hg : 1 - t ≤ |log t| := by
      linarith only [Real.log_le_sub_one_of_pos hp,neg_le_abs (log t)]
    have h1 := mul_le_mul_of_nonneg_left ht (abs_nonneg (log t))
    have h2 := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
    unfold cost
    linarith only [h1,h2,hg]

/-- One coefficient (either zero or one) handles the entire ray.
Only the ordering across the boundary is needed. -/
theorem select_coefficient {Ω : Type*} (u w : Ω → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x)
    (cross : ∀ x y, w x ≤ 1 → 1 < w y → u y ≤ u x) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ x,
      max (excess (u x) (w x)) 0 ≤
        2*cost (u x) + a * (w x * excess (u x) (w x)) := by
  by_cases bound : ∀ x, w x ≤ 1 → 1/2 ≤ u x
  · refine ⟨1, Or.inr rfl, fun x => ?_⟩
    rw [one_mul,excess]
    by_cases h : w x ≤ 1
    · rw [if_pos h]
      exact high_inside (bound x h) (hw x) h
    · rw [if_neg h, sub_zero, max_eq_left (hu x)]
      have nn : 0 ≤ cost (u x) := mul_nonneg (hu x) (abs_nonneg _)
      linarith only [nn, mul_le_mul_of_nonneg_right (not_le.mp h).le (hu x)]
  · push Not at bound
    obtain ⟨x,hx,h⟩ := bound
    refine ⟨0, Or.inl rfl, fun y => ?_⟩
    rw [zero_mul, add_zero,excess]
    by_cases hb : w y ≤ 1
    · rw [if_pos hb]
      have nn : 0 ≤ cost (u y) := mul_nonneg (hu y) (abs_nonneg _)
      linarith only [nn,positive_excess (hu y)]
    · rw [if_neg hb, sub_zero, max_eq_left (hu y)]
      exact low_density (hu y) ((cross x y hx (not_le.mp hb)).trans_lt h)

/-- The integrated comparison for any measure, including radial measures
of infinite total mass, under the matched-moment hypothesis. -/
theorem matched_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (u w : Ω → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x)
    (cross : ∀ x y, w x ≤ 1 → 1 < w y → u y ≤ u x)
    (ic : Integrable (fun x => cost (u x)) μ)
    (ie : Integrable (fun x => max (excess (u x) (w x)) 0) μ)
    (im : Integrable (fun x => w x * excess (u x) (w x)) μ)
    (hm : ∫ x, w x * excess (u x) (w x) ∂μ = 0) :
    (∫ x, max (excess (u x) (w x)) 0 ∂μ) ≤ 2 * ∫ x, cost (u x) ∂μ := by
  obtain ⟨a, _, h⟩ := select_coefficient u w hu hw cross
  have hi := integral_mono ie ((ic.const_mul 2).add (im.const_mul a)) h
  simpa only [Pi.add_apply,integral_add (ic.const_mul 2) (im.const_mul a),
    integral_const_mul, hm,mul_zero,add_zero] using hi

#print axioms positive_excess
#print axioms low_density
#print axioms select_coefficient
#print axioms matched_moment

end
end Slicing.Ray
