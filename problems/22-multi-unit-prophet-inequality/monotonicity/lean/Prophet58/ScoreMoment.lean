import Prophet58.HeatBeta
import Mathlib.Data.Complex.ExponentialBounds

/-! A fourth central moment suffices beyond the first capacity. -/
namespace Prophet58.Score
noncomputable section
open Set Threshold
set_option maxHeartbeats 3000000

variable {k m : ℕ} {a N K : ℝ}

theorem fourth_aux {v w t : ℝ} (hn : 0 < N) (ha : 0 < a) (hs : 3*a ≤ 1)
    (h₂ : (N+1)*v=a*(1-a)*N)
    (h₃ : (N+2)*w=2*((1-2*a)*v))
    (h₄ : (N+3)*t=3*(a*(1-a)*v+(1-2*a)*w)) :
    N^2*t ≤ 3*a*(N*a+2) := by
  have b : 0 ≤ 1-a := by linarith only [ha,hs]
  have c : 0 ≤ 1-2*a := by linarith only [ha,hs]
  have vp : 0 ≤ v := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < N+1)
    rw [h₂]
    positivity
  have vu : v ≤ a := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h₂,vp,mul_nonneg hn.le (sq_nonneg a)]
  have wp : 0 ≤ w := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < N+2)
    rw [h₃]
    positivity
  have wu : N*w ≤ 2*a := by
    linarith only [h₃,wp,vu,mul_nonneg ha.le vp]
  have tp : 0 ≤ t := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < N+3)
    rw [h₄]
    positivity
  have u : N*t ≤ 3*(a*a+w) := by
    linarith only [h₄,tp,mul_nonneg ha.le wp,
      mul_le_mul_of_nonneg_left vu ha.le,mul_nonneg (sq_nonneg a) vp]
  linarith only [wu,mul_le_mul_of_nonneg_left u hn.le]

theorem fourth (e : N=(k:ℝ)+m+3) (h : N*a=(k:ℝ)+1)
    (ha : 0 < a) (hs : 3*a ≤ 1) :
    N^2*Heat.central k m a 4 ≤ 3*a*(N*a+2) := by
  have w : ((k:ℝ)+m+3)*a=(k:ℝ)+1 := by rw [←e,h]
  have u := Heat.central_step e h 0
  have v := Heat.central_step e h 1
  have t := Heat.central_step e h 2
  norm_num [Heat.central_zero,Heat.central_one w,←e] at u v t
  apply fourth_aux (v:=Heat.central k m a 2) (w:=Heat.central k m a 3)
    (by rw [e];positivity) ha hs
  · linarith only [u]
  · linarith only [v]
  · linarith only [t]

theorem quartic (a p : ℝ) :
    (2048*a^3)*max (p-3*a) 0 ≤ 27*(p-a)^4 := by
  rcases le_total p (3*a) with b|b
  · rw [max_eq_right (sub_nonpos.mpr b),mul_zero]
    positivity
  rw [max_eq_left (sub_nonneg.mpr b)]
  linarith only [mul_nonneg (sq_nonneg (3*(p-a)-8*a))
    (add_nonneg (sq_nonneg ((p-a)+8*a)) (mul_nonneg
      (show (0:ℝ) ≤ 2 by norm_num) (sq_nonneg (p-a))))]

theorem excess_bound (e : N=(k:ℝ)+m+3) (h : N*a=(k:ℝ)+1)
    (ha : 0 < a) (hs : 3*a ≤ 1) :
    2048*(N*a)^2*supply k (m+1) (fun p => max (p-3*a) 0) ≤ 81*(N*a+2) := by
  let f := fun p : ℝ => max (p-3*a) 0
  let g := fun p : ℝ => (p-a)^4
  have u := supply_mono k (m+1) (f:=(2048*a^3) • f) (g:=(27:ℝ) • g)
    (by change Continuous (fun p => 2048*a^3 * max (p-3*a) 0);fun_prop)
    (by change Continuous (fun p : ℝ => 27*(p-a)^4);fun_prop)
    (fun p _ => quartic a p)
  rw [supply_mul,supply_mul,supplied k m g] at u
  change 2048*a^3*supply k (m+1) (fun p => max (p-3*a) 0) ≤ 27*Heat.central k m a 4 at u
  apply le_of_mul_le_mul_left _ ha
  linarith only [fourth e h ha hs,mul_le_mul_of_nonneg_left u (sq_nonneg N)]

theorem excess_two (e : N=(k:ℝ)+m+3) (h : N*a=(k:ℝ)+1)
    (ha : 0 < a) (hs : 3*a ≤ 1) (hk : 2 ≤ N*a) :
    supply k (m+1) (fun p => max (p-3*a) 0) ≤ 1/25 := by
  have z : 0 < N*a := by linarith only [hk]
  apply le_of_mul_le_mul_left _ (show 0 < 2048*(N*a)^2 by positivity)
  linarith only [excess_bound e h ha hs,hk,sq_nonneg (N*a-2)]

theorem excess_three (e : N=(k:ℝ)+m+3) (h : N*a=(k:ℝ)+1)
    (ha : 0 < a) (hs : 3*a ≤ 1) (hk : 3 ≤ N*a) :
    supply k (m+1) (fun p => max (p-3*a) 0) ≤ 11/500 := by
  have z : 0 < N*a := by linarith only [hk]
  apply le_of_mul_le_mul_left _ (show 0 < 2048*(N*a)^2 by positivity)
  linarith only [excess_bound e h ha hs,hk,sq_nonneg (N*a-3)]

theorem one_tail (n : ℕ) (p : ℝ) :
    Beta.capped p n 1 = 1-(1-p)^n := by
  induction n with
  | zero => simp [Beta.capped]
  | succ i ih =>
    rw [Beta.capped,ih,pow_succ,show Beta.capped p i 0=0 by cases i <;> rfl]
    ring

theorem exp_small : Real.exp (-3) ≤ 1/20 := by
  have b : (2718/1000:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have u := pow_le_pow_left₀ (by norm_num) b 3
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (3:ℝ) = ↑(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
  linarith only [u]

theorem exp_tail (n : ℕ) (h : (n:ℝ)*a=1) (hs : 3*a ≤ 1) :
    (1-3*a)^n ≤ 1/20 := by
  have b : 1-3*a ≤ Real.exp (-(3*a)) := by
    linarith only [Real.add_one_le_exp (-(3*a))]
  have u := pow_le_pow_left₀ (sub_nonneg.mpr hs) b n
  rw [←Real.exp_nat_mul,show (n:ℝ)* -(3*a) = -3 by linarith only [h]] at u
  exact u.trans exp_small

end
end Prophet58.Score
