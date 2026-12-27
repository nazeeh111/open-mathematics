import Prophet58.MomentFormula

/-! Numerical estimates for the central range. The longer horizon
has K slots and M available rejections. -/
namespace Prophet58.Lag
noncomputable section
open Real
set_option maxHeartbeats 900000

structure Zone (K M D : ℝ) : Prop where
  big : 1500 ≤ K
  low : K ≤ 8*M
  sq : D^2 = K*M/(K+M)
  pos : 0 < D
  small : D ≤ 25

namespace Zone
variable {K M D : ℝ} (h : Zone K M D)
include h

theorem kp : 0 < K := by linarith only [h.big]
theorem size : 187 ≤ M := by linarith only [h.big,h.low]
theorem mp : 0 < M := by linarith only [h.size]
theorem frac : M/(K+M) ≤ 5/12 := by
  have a := h.kp
  have t : K*(M/(K+M)) ≤ 625 := by
    rw [← mul_div_assoc,← h.sq]
    linarith only [pow_le_pow_left₀ h.pos.le h.small 2]
  exact le_of_mul_le_mul_left (by linarith only [t,h.big]) a

theorem ratio : M/K ≤ 5/7 := by
  have a := h.kp
  have b := h.mp
  have t := h.frac
  rw [div_le_iff₀ (by positivity : 0 < K+M)] at t
  rw [div_le_iff₀ a]
  linarith only [t]

theorem left : D/K ≤ 1/60 := by
  rw [div_le_iff₀ h.kp]
  linarith only [h.small,h.big]

theorem right : 7/2*(D/M) < 1 := by
  rw [← mul_div_assoc,div_lt_iff₀ h.mp]
  linarith only [h.small,h.size]

theorem loss :
    152/1000+1175/10000*(D/K) ≤ Moment.target (D/M) (D/K) := by
  have a := h.kp
  have b := h.mp
  have e := pow_le_pow_left₀ (div_nonneg h.pos.le a.le) h.left 2
  have k : (D/M)^2+(D/M)*(D/K)=1/M := by
    rw [div_pow,div_mul_div_comm,← pow_two,h.sq]
    field_simp
    ring
  have v := one_div_le_one_div_of_le (by norm_num) h.size
  have t := h.pos
  unfold Moment.target
  linarith only [e,k,v,show 0 ≤ D/M*(D/K) by positivity]

theorem large_tail : M/400 < D*Moment.target (D/M) (D/K) := by
  have t := h.pos
  have a := h.kp
  have b := h.mp
  have z : 7/12 ≤ D*(D/M) := by
    rw [← mul_div_assoc,← _root_.sq,h.sq,div_right_comm,mul_div_cancel_right₀ _ b.ne']
    have d : K/(K+M)+M/(K+M) = 1 := by rw [← add_div,div_self (by positivity)]
    linarith only [h.frac,d]
  have x : 7/12 ≤ 25*(D/M) := z.trans
    (mul_le_mul_of_nonneg_right h.small (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ b] at x
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h.loss t.le)
  linarith only [x,t,show 0 ≤ D*(D/K) by positivity]

theorem gap :
    1/10000+(14366/100000+72/1000*(8/100+7/2*(D/K))) <
      Moment.target (D/M) (D/K) := by
  linarith only [h.loss,h.left]

end Zone
end
end Prophet58.Lag
