import Lag.Tilt
import Lag.Range
import Prophet58.MarginRate

/-! Calibration forces every interior action below a common bound. -/
namespace Prophet58.Lag
noncomputable section
set_option maxHeartbeats 850000

def step (K M D : ℝ) := M/(K+M)*(1-7/2*(D/M))

namespace Zone
variable {K M D : ℝ} (h : Zone K M D)
include h

theorem step_range : 0 < step K M D ∧ step K M D < 1 := by
  have a := h.kp
  have b := h.mp
  have c := h.pos
  exact ⟨mul_pos (by positivity) (sub_pos.mpr h.right),
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 (by positivity))) (h.frac.trans_lt (by norm_num))⟩

theorem shifted :
    step K M D * (1+7/2*(D/K)) + (1-step K M D)*(1-7/2*(D/M)) =
      (1+7/2*(D/K))*(1-7/2*(D/M)) := by
  have a := h.kp
  have b := h.mp
  unfold step
  field_simp
  ring

theorem second :
    K*(7/2*(D/K))^2+M*(7/2*(D/M))^2=49/4 := by
  have a := h.kp
  have b := h.mp
  rw [mul_pow,mul_pow,div_pow D K,div_pow D M,h.sq]
  field_simp
  ring

theorem third : K*(7/2*(D/K))^3 ≤ 3/8 := by
  have a := h.kp
  have d := h.pos
  have u := pow_le_pow_left₀ (div_nonneg d.le a.le) h.left 2
  have A := mul_le_mul_of_nonneg_left u d.le
  have B : K*(7/2*(D/K))^3 = (7/2)^3 * (D*(D/K)^2) := by
    field_simp
    ring
  rw [B]
  linarith only [A,h.small]

end Zone

variable {k m : ℕ} {D : ℝ}

theorem cap (C : Calibration k m) (h : Zone (k+1) (m+2) D)
    (H : D*Moment.target (D/(m+2)) (D/(k+1)) < deficit C.t) :
    C.p < 1-step (k+1) (m+2) D := by
  have a := h.kp
  have b := h.mp
  have d := h.pos
  obtain ⟨l,r⟩ := h.step_range
  have s := sub_nonneg.mpr r.le
  have t := sub_le_self 1 l.le
  have tail := at_cutoff k m (by positivity : 0 ≤ 7/2*(D/(k+1:ℝ)))
    (by positivity) h.right (by field_simp; ring) h.second h.third s t
    (by rw [sub_sub_cancel];exact h.shifted.le)
  have z := h.large_tail.trans H
  have v : val (k+1) (k+m+3) ≤ 1 := by
    rw [C.exact_deficit] at z
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (le_trans (by positivity) z.le) a)
  apply Margin.cutoff_bound C le_rfl le_rfl ⟨s,t⟩ (mul_le_of_le_one_right b.le v)
  apply lt_of_le_of_lt _ z
  rw [show ((m:ℝ)+2)/400 = ((m:ℝ)+2)*(1/400) by ring]
  exact mul_le_mul_of_nonneg_left tail b.le

end
end Prophet58.Lag
