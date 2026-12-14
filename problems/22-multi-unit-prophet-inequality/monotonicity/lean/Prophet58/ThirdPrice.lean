import Prophet58.ThirdPolynomial
import Prophet58.PriceTwo

/-! A single tilt when there are at least three slots. -/

namespace Prophet58.Third
noncomputable section
open Real
variable {K : ℕ} {a x : ℝ}

theorem power_bound (hk : (K:ℝ)*x=1) (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    (1+3*x/4)^K ≤ (21171/10000)*(1-correction x+correction x^2/2) := by
  have u := mul_le_mul_of_nonneg_left (log_small hx) (Nat.cast_nonneg (α := ℝ) K)
  rw [← mul_assoc,hk,one_mul] at u
  have y := exp_le_exp.mpr u
  rw [exp_nat_mul,exp_log (show 0 < 1+3*x/4 by positivity),sub_eq_add_neg,exp_add] at y
  exact y.trans (mul_le_mul exp_three_quarters (Second.exp_quadratic (correction_nn hx hu))
    (exp_pos _).le (by norm_num))

theorem power_compare (hk : (K:ℝ)*x=1) (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    obstacle x ((1+3*x/4)^K) <
      exp (((K:ℝ)+3)*log (1+3*x) - price x) := by
  have e := power_bound hk hx hu
  have h : obstacle x ((1+3*x/4)^K) ≤ major x := by
    have z := mul_le_mul_of_nonneg_left e (pow_nonneg
      (show 0 ≤ 1+3*x/4 by positivity) 3)
    unfold major obstacle
    linarith only [z]
  have u := mul_le_mul_of_nonneg_left (log_big hx)
    (show (0:ℝ) ≤ K+3 by positivity)
  rw [← mul_assoc,add_mul,hk] at u
  exact (h.trans_lt (exp_obstacle hx hu)).trans_le (exp_le_exp.mpr (sub_le_sub u le_rfl))

theorem test (hk : (K:ℝ)*x = 1) (hx : 0 ≤ x) (hu : x ≤ 1/3)
    (ha : 0 < a) (hb : a < 1) (hv : a*(1+3*x)=1) :
    stoppedMoment a ((1+3*x)*log 3) (forcePrice a (log 4)) K 3 <
      exp (-H x-(((1+3*x)*log 3)+log 4-H x*x)*(202/1000)) := by
  have hs : exp (-(a*((1+3*x)*log 3))) = 1/3 := by
    rw [← mul_assoc,hv,one_mul,Second.quarter (by norm_num)]
  have hi : a+(1-a)*exp (-log 4) = a*(1+3*x/4) := by
    rw [Second.quarter (by norm_num)]
    linarith only [hv]
  have e := power_compare hk hx hu
  have he := mul_lt_mul_of_pos_left e (pow_pos ha (K+3))
  have w : log a + log (1+3*x) = 0 := by
    rw [← log_mul ha.ne' (by positivity),hv,log_one]
  have t : a^(K+3) = exp (((K:ℝ)+3)*log a) := by
    rw [show (K:ℝ)+3=↑(K+3:ℕ) by push_cast; rfl,exp_nat_mul,exp_log ha]
  rw [form _ ha hb _ _ _ _ hs hi,factor hk hb hv]
  apply lt_of_lt_of_le he
  rw [t,← exp_add,exp_le_exp,price]
  linarith only [congrArg (fun z => ((K:ℝ)+3)*z) w,Second.log_four,
    mul_le_mul_of_nonneg_left ln3 (show (0:ℝ) ≤ 1+3*x by positivity)]

end
end Prophet58.Third
