import RatioLayout
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The eligibility predicate includes interval, branch and threshold
tests. A single parity of floor(y/d) prevents collisions. The final
scalar identity computes the mean from the two edge probabilities. -/
namespace Balance.Inversion
noncomputable section
open Classical
variable (d parity : ℤ) (eligible : ℤ → Prop)

def start (y : ℤ) : Prop := eligible y ∧ (y/d)%2 = parity

theorem next_not_start (hd : 0 < d) (y : ℤ)
    (hy : start d parity eligible y) : ¬start d parity eligible (y+d) := by
  intro h
  have h1 := hy.2
  have h2 := h.2
  rw [Int.add_ediv_of_dvd_right (dvd_refl d), Int.ediv_self hd.ne'] at h2
  omega

def swapStep (y : ℤ) : ℤ :=
  if start d parity eligible y then y+d else
    if start d parity eligible (y-d) then y-d else y

theorem swap_forward (y : ℤ) (hy : start d parity eligible y) :
    swapStep d parity eligible y = y+d := by
  rw [swapStep, if_pos hy]

theorem swap_backward (hd : 0 < d) (y : ℤ) (hy : start d parity eligible y) :
    swapStep d parity eligible (y+d) = y := by
  rw [swapStep, if_neg (next_not_start d parity eligible hd y hy),
      add_sub_cancel_right, if_pos hy]

theorem swaps_involutive (hd : 0 < d) :
    Function.Involutive (swapStep d parity eligible) := by
  intro y
  by_cases h : start d parity eligible y
  · rw [swap_forward d parity eligible y h, swap_backward d parity eligible hd y h]
  by_cases h1 : start d parity eligible (y-d)
  · have hs : swapStep d parity eligible y = y-d := by rw [swapStep, if_neg h, if_pos h1]
    rw [hs, swap_forward d parity eligible (y-d) h1, sub_add_cancel]
  · simp only [swapStep, if_neg h, if_neg h1]

theorem swaps_preserve (P : ℤ → Prop)
    (fits : ∀ y, eligible y → P y ∧ P (y+d))
    {y : ℤ} (hy : P y) : P (swapStep d parity eligible y) := by
  unfold swapStep
  split
  next h => exact (fits y h.1).2
  next =>
    split
    next h => exact (fits (y-d) h.1).1
    next => exact hy

theorem swaps_bound (hd : 0 < d) (y : ℤ) :
    |swapStep d parity eligible y - y| ≤ d := by
  unfold swapStep
  rw [abs_le]
  split
  · constructor <;> omega
  · split <;> constructor <;> omega

def restricted (hd : 0 < d) (P : ℤ → Prop)
    (fits : ∀ y, eligible y → P y ∧ P (y+d)) :
    {y : ℤ // P y} ≃ {y : ℤ // P y} where
  toFun y := ⟨swapStep d parity eligible y, swaps_preserve d parity eligible P fits y.property⟩
  invFun y := ⟨swapStep d parity eligible y, swaps_preserve d parity eligible P fits y.property⟩
  left_inv y := Subtype.ext (swaps_involutive d parity eligible hd y.val)
  right_inv y := Subtype.ext (swaps_involutive d parity eligible hd y.val)

theorem scheme_mean (M t branch W V : ℝ) (hM : 0 < M) (ht : 0 < t) :
    (2*t*branch)/(2*M) * ((1/2 + M/t*W) - (1/2 + M/t*V)) =
    branch * (W-V) := by
  field_simp
  ring

theorem probability_window (M t W : ℝ) (hM : 0 < M) (ht : 0 < t)
    (hW : 2*M*|W| ≤ t) :
    0 ≤ 1/2 + M/t*W ∧ 1/2 + M/t*W ≤ 1 := by
  rw [div_mul_eq_mul_div]
  have hp := mul_le_mul_of_nonneg_left (le_abs_self W) hM.le
  have hm := mul_le_mul_of_nonneg_left (neg_le_abs W) hM.le
  have hlo : -(1/2 : ℝ) ≤ M*W/t := (le_div_iff₀ ht).mpr (by linarith)
  have hhi : M*W/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  constructor <;> linarith

end
end Balance.Inversion
