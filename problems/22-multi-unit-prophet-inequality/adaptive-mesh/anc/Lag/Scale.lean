import Lag.Cutoff
import Lag.Reserve
import Prophet58.CoinCorrection

/-! Compare the variance allowance and the loss at the same budgets. -/
namespace Prophet58.Lag
noncomputable section
open Coin
set_option maxHeartbeats 1000000

def allowance (K D : ℝ) := D*(14366/100000+72/1000*(8/100+7/2*(D/K)))

namespace Zone
variable {K M D : ℝ} (h : Zone K M D)
include h

theorem ratio_eq : M/(K+M) = D^2/K := by
  have a := h.kp
  rw [h.sq,div_right_comm,mul_div_cancel_left₀ _ a.ne']

theorem step_small : step K M D ≤ D^2/K := by
  have a := h.kp
  have b := h.mp
  have d := h.pos
  rw [← h.ratio_eq,step]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem factor_bound :
    Mesh.factor (step K M D)*M ≤ D^2*(1+7/2*(D/K)+25/336) := by
  have a := h.kp
  have b := h.mp
  have d := h.pos
  have p := h.step_range.1
  have y := h.step_small
  have t : step K M D ≤ 5/12 := y.trans (h.ratio_eq ▸ h.frac)
  have e := mul_le_mul t y p.le (by norm_num)
  have k := mul_le_mul_of_nonneg_right h.ratio (sq_nonneg D)
  have j : step K M D ^2*M ≤ (25/84)*D^2 := by
    rw [show M/K*D^2 = D^2/K*M by ring] at k
    linarith only [k,mul_le_mul_of_nonneg_right e b.le]
  have u : (1-step K M D)*M=D^2*(1+7/2*(D/K)) := by
    rw [step,h.sq]
    field_simp
    ring
  unfold Mesh.factor
  linarith only [j,u]

theorem variance_budget :
    Mesh.factor (step K M D)*(7/54*M)+step K M D ≤
      7/54*D^2*(1+(8/100+7/2*(D/K))) := by
  have e := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by norm_num) h.big) (sq_nonneg D)
  simp only [← mul_div_assoc,mul_one] at e
  linarith only [h.factor_bound,h.step_small,e,sq_nonneg D]

theorem allow_pos : 0 < allowance K D := by
  have t := h.pos
  have k := h.kp
  unfold allowance
  positivity

theorem scale_lower : 100 ≤ D^2 := by
  have a := h.kp
  have b := h.mp
  have z : D^2=M*(1-M/(K+M)) := by
    rw [h.sq]
    field_simp
    ring
  rw [z]
  have v : 7/12 ≤ 1-M/(K+M) := by linarith only [h.frac]
  linarith only [mul_le_mul_of_nonneg_left v b.le,h.size]

theorem allow_min : coeff^2*saving ≤ allowance K D ^ 2 := by
  have d := h.pos
  have k := h.kp
  have t : D*(14366/100000) ≤ allowance K D :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) d.le
  have b := pow_le_pow_left₀ (by positivity) t 2
  unfold coeff saving
  linarith only [b,h.scale_lower]

theorem allow_total :
    coeff^2*(Mesh.factor (step K M D)*(7/54*M)+step K M D) ≤ allowance K D ^ 2 := by
  apply le_trans (mul_le_mul_of_nonneg_left h.variance_budget (sq_nonneg coeff))
  rw [allowance,mul_pow D,show coeff^2*(7/54*D^2*(1+(8/100+7/2*(D/K)))) =
      D^2*(coeff^2*(7/54)*(1+(8/100+7/2*(D/K)))) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
  have d := h.pos
  have k := h.kp
  unfold coeff
  generalize ht : 8/100+7/2*(D/K) = t
  have hp : 0 ≤ t := by rw [← ht]; positivity
  linarith only [hp,sq_nonneg t]

theorem slack :
    D/10000 < D*Moment.target (D/M) (D/K) - allowance K D := by
  unfold allowance
  linarith only [mul_lt_mul_of_pos_left h.gap h.pos]

end Zone
end
end Prophet58.Lag
