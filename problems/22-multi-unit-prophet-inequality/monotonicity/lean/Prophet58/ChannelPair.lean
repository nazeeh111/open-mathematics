import Prophet58.PairTail

/-! At two selections, it suffices to change the first hinge used to
estimate the expected length of the forced suffix. -/
namespace Prophet58.Channel
noncomputable section
open Pair Real
set_option maxHeartbeats 1200000

theorem rebate {m : ℕ} (hm : 638 ≤ m) :
    (1-1/50:ℝ)^(m+3)*(2+(m+2:ℝ)*(1/50)) ≤ 1/10000 := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ,pow_succ _ (m+3)]
    have a : (0:ℝ) ≤ (1-1/50)^(m+3) := by positivity
    have u := mul_nonneg a (Nat.cast_nonneg (α := ℝ) m)
    linarith only [a,u]

theorem forced_rebate {m : ℕ} (hm : 638 ≤ m) (C : Calibration 1 m) :
    49/50*forced C.t ≤ deficit C.t + 1/10000 := by
  have v := linear_rebate C.allocated (1/50)
  rw [C.pool _ (hinge_cont _),← Threshold.supplied,
    first_hinge _ (by norm_num) (by norm_num),Nat.cast_succ] at v
  have u := rate_bound m (by omega)
  have a := mul_le_mul u.2 (rebate hm) (by positivity) (by norm_num)
  rw [show (m:ℝ)+1+1=m+2 by ring] at v
  linarith only [v,a]

theorem pair_margin {m : ℕ} (hm : 638 ≤ m) (C : Calibration 1 m) :
    3/1000 < deficit C.t-cost (m+2) C.t := by
  have h : 252 ≤ m := by omega
  have e := net_bound h C
  have u := C.exact_deficit
  unfold net at e
  norm_num at u
  linarith only [e,fee_bound h C,forced_rebate hm C,u,loss m h]

theorem pair_bound {m : ℕ} (hm : 638 ≤ m) (C : Calibration 1 m) :
    Prophet58.scale 1 m / 500 < deficit C.t - cost (m+2) C.t := by
  have d : Prophet58.scale 1 m ≤ 3/2 := by
    rw [Prophet58.scale,sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact lt_of_le_of_lt (by linarith only [d]) (pair_margin hm C)

end
end Prophet58.Channel
