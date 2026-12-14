import Prophet58.TwoMoment
import Prophet58.TwoPolynomial

/-!
With at least two slots, both exponential discounts can be 1/4.
Factoring out the probability of spending all slots in succession
leaves the single power (1+x/2)^K with x=1/K.
-/
namespace Prophet58.Second
noncomputable section
open Real

variable {K : ℕ} {a x : ℝ}

theorem quarter {z : ℝ} (hz : 0 < z) : exp (-log z) = 1/z := by
  rw [exp_neg,exp_log hz,one_div]

theorem quarter_moment (hk : (K:ℝ)*x = 1) (ha : 0 < a) (hb : a < 1)
    (hv : a*(1+2*x)=1) :
    stoppedMoment a ((1+2*x)*log 4) (forcePrice a (log 4)) K 2 =
      a^(K+2) * obstacle x ((1+x/2)^K) := by
  have hq : 1-a=2*a*x := by linarith only [hv]
  have hr : (K:ℝ)*(1-a)=2*a := by rw [hq]; linear_combination 2*a*hk
  have hs : a*((1+2*x)*log 4)=log 4 := by rw [← mul_assoc,hv,one_mul]
  have hf : exp (-forcePrice a (log 4)) = a*(1+x/2) := by
    rw [discount ha hb,quarter (by norm_num),hq]
    ring
  have u := geom_two (1-a) a (forcePrice a (log 4)) K
  rw [hf, show a*(1+x/2)-a = (1-a)/4 by rw [hq];ring,div_pow] at u
  have e : edge (1-a) a (forcePrice a (log 4)) 2 K =
      16*((a*(1+x/2))^(K+2)-((K:ℝ)+1)*(a*(1+x/2))^2*a^K+
        K*(a*(1+x/2))*a^(K+1)) := by
    apply mul_left_cancel₀ (show (1-a)^2 ≠ 0 from (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hb.ne')).ne')
    linear_combination 16 * u
  rw [stoppedMoment,twos,hs,quarter (by norm_num),hr,e,
    mul_pow _ _ (K+2),pow_add a K 2,pow_add (1+x/2) K 2,pow_succ a K,obstacle]
  have t : a^2*(1+2*x)^2 = 1 := by rw [← mul_pow,hv,one_pow]
  linear_combination
    -(a^K/16)*t - (a^K*a/2)*hv - 8*a^K*a^2*(1+x/2)*hk

theorem power_bound (hk : (K:ℝ)*x=1) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (1+x/2)^K ≤ (1649/1000)*(1-correction x+(correction x)^2/2) := by
  have h : 0 ≤ correction x := by
    unfold correction
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]
  have u := mul_le_mul_of_nonneg_left (log_small hx) (Nat.cast_nonneg (α := ℝ) K)
  rw [← mul_assoc,hk,one_mul] at u
  have y := exp_le_exp.mpr u
  rw [exp_nat_mul,exp_log (show 0 < 1+x/2 by positivity),sub_eq_add_neg,exp_add] at y
  exact y.trans (mul_le_mul exp_half (exp_quadratic h) (exp_pos _).le (by norm_num))

theorem power_compare (hk : (K:ℝ)*x=1) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    obstacle x ((1+x/2)^K) <
      exp (((K:ℝ)+2)*log (1+2*x) - price x) := by
  have e := power_bound hk hx hu
  have h : obstacle x ((1+x/2)^K) ≤ major x := by
    unfold major obstacle
    exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub e le_rfl) (by positivity))) le_rfl
  have u := mul_le_mul_of_nonneg_left (log_big hx)
    (show (0:ℝ) ≤ K+2 by positivity)
  rw [← mul_assoc,add_mul,hk] at u
  exact (h.trans_lt (exp_obstacle hx hu)).trans_le (exp_le_exp.mpr (sub_le_sub u le_rfl))

theorem quarter_test (hk : (K:ℝ)*x = 1) (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (ha : 0 < a) (hb : a < 1) (hv : a*(1+2*x)=1) :
    stoppedMoment a ((1+2*x)*log 4) (forcePrice a (log 4)) K 2 <
      exp (-(1/2)-(((1+2*x)*log 4)+log 4-(1/2)*x)*(29/200)) := by
  have e := power_compare hk hx hu
  have he := mul_lt_mul_of_pos_left e (pow_pos ha (K+2))
  have w : log a + log (1+2*x) = 0 := by
    rw [← log_mul ha.ne' (by positivity),hv,log_one]
  have t : a^(K+2) = exp (((K:ℝ)+2)*log a) := by
    rw [show (K:ℝ)+2=↑(K+2:ℕ) by push_cast; rfl,exp_nat_mul,exp_log ha]
  rw [quarter_moment hk ha hb hv]
  apply lt_of_lt_of_le he
  rw [t,← exp_add,exp_le_exp,price]
  linarith only [congrArg (fun z => ((K:ℝ)+2)*z) w,
    mul_le_mul_of_nonneg_left log_four (show (0:ℝ) ≤ 2+2*x by positivity)]

end
end Prophet58.Second
