import Prophet58.GateComplete
import Mathlib.Analysis.SpecificLimits.Normed

/-! The exhaustion probability for the constant action q, stopped at
j selections or b rejections. The comparison with a product gives
convergence to zero for every fixed rejection budget. -/
namespace Prophet58.Geom
noncomputable section
open Filter Topology

def overrun (q : ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | _+1,0 => 0
  | j+1,b+1 => mix q (overrun q j (b+1)) (overrun q (j+1) b)
termination_by j b => j+b

variable {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)
include hq hu

theorem overrun_nn (j b : ℕ) : 0 ≤ overrun q j b := by
  induction j generalizing b with
  | zero => rw [overrun]; exact zero_le_one
  | succ j ih =>
    induction b with
    | zero => rw [overrun]
    | succ b ir =>
      rw [overrun,mix]
      exact add_nonneg (mul_nonneg hq (ih _)) (mul_nonneg (sub_nonneg.mpr hu.le) ir)

theorem overrun_le (j b : ℕ) :
    overrun q j b ≤ ((1+q)/2)^j*(1+q)^b := by
  induction j generalizing b with
  | zero =>
    rw [overrun,pow_zero,one_mul]
    exact one_le_pow₀ (le_add_of_nonneg_right hq)
  | succ j ih =>
    induction b with
    | zero => rw [overrun]; positivity
    | succ b ir =>
      rw [overrun]
      apply (mix_mono hq hu.le (ih _) ir).trans
      rw [mix,pow_succ _ j,pow_succ _ b]
      exact le_of_eq (by ring)

theorem overrun_limit (b : ℕ) :
    Tendsto (fun j => overrun q j b) atTop (𝓝 0) := by
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (1+q)/2) (by linarith only [hu])).mul_const ((1+q)^b)
  rw [zero_mul] at l
  exact squeeze_zero (fun j => overrun_nn hq hu j b)
    (fun j => overrun_le hq hu j b) l

end
end Prophet58.Geom
