import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The small-scale limit and comparison used for the scalar lower bound. -/

open Filter
open scoped Topology

namespace IntegerLatticeTiles

/-- The lower-bound expression before sending its positive scale to zero. -/
noncomputable def ballBound (v c s : ℝ) : ℝ :=
  Real.sqrt ((2 * v / s) * Real.log (1 + c * s / v))

/-- Squeeze the scaled logarithm between its elementary rational bounds. -/
theorem tendsto_ballBound_zero_right {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    Tendsto (ballBound v c) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * c))) := by
  have hId : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDen : Tendsto (fun s : ℝ => 1 + c * s / v) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero, zero_div, add_zero] using
      (tendsto_const_nhds.add ((tendsto_const_nhds.mul hId).div_const v) :
        Tendsto (fun s : ℝ => 1 + c * s / v) (𝓝[>] 0) (𝓝 (1 + c * 0 / v)))
  have hLower : Tendsto (fun s : ℝ => 2 * c / (1 + c * s / v))
      (𝓝[>] 0) (𝓝 (2 * c)) := by
    simpa only [div_one] using tendsto_const_nhds.div hDen one_ne_zero
  have hSqueeze : Tendsto (fun s : ℝ => (2 * v / s) * Real.log (1 + c * s / v))
      (𝓝[>] 0) (𝓝 (2 * c)) := by
    refine hLower.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      have hDenPos : 0 < 1 + c * s / v := by positivity
      calc
        2 * c / (1 + c * s / v) = (2 * v / s) * (1 - (1 + c * s / v)⁻¹) := by
          field_simp [hv.ne', hs.ne', hDenPos.ne']
          ring
        _ ≤ (2 * v / s) * Real.log (1 + c * s / v) :=
          mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hDenPos) (by positivity)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      have hDenPos : 0 < 1 + c * s / v := by positivity
      calc
        (2 * v / s) * Real.log (1 + c * s / v) ≤ (2 * v / s) * (1 + c * s / v - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hDenPos) (by positivity)
        _ = 2 * c := by
          field_simp [hv.ne', hs.ne']
          ring
  exact hSqueeze.sqrt

/-- A single real lower limit that dominates the bounds at positive scales below `v`
also dominates their right-hand limit. -/
theorem sqrt_two_mul_le_of_ballBounds {v c lower : ℝ} (hv : 0 < v) (hc : 0 < c)
    (h : ∀ s : ℝ, 0 < s → s < v → ballBound v c s ≤ lower) : Real.sqrt (2 * c) ≤ lower := by
  apply le_of_tendsto (tendsto_ballBound_zero_right hv hc)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)] with s hs hsv
  exact h s hs hsv

/-- If the coefficient is greater than one, the dominated lower limit exceeds `√2`. -/
theorem sqrt_two_lt_of_ballBounds {v c lower : ℝ} (hv : 0 < v) (hc : 1 < c)
    (h : ∀ s : ℝ, 0 < s → s < v → ballBound v c s ≤ lower) : Real.sqrt 2 < lower := by
  have hb : Real.sqrt 2 < Real.sqrt (2 * c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  exact hb.trans_le (sqrt_two_mul_le_of_ballBounds hv (by linarith) h)

#print axioms tendsto_ballBound_zero_right
#print axioms sqrt_two_mul_le_of_ballBounds
#print axioms sqrt_two_lt_of_ballBounds

end IntegerLatticeTiles
