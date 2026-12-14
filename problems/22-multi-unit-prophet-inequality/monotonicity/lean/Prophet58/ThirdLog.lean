import Prophet58.LogSandwich
import Prophet58.EntropyCeiling

/-! Explicit price bounds for the three-rejection comparison. -/

namespace Prophet58.Third
noncomputable section
open Real

def correction (x : ℝ) :=
  (3/4)*((3*x/4)/2-(3*x/4)^2/3+(3*x/4)^3/4-(3*x/4)^4/5)
def lower (x : ℝ) := 3/(1+3*x/2)+(3*x/2)^2/(1+3*x/2)^3
def H (x : ℝ) := 473/1000-12/100*x^2

theorem exponent {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3-x^4/4+x^5/5 := by
  apply sub_nonneg.mp
  refine Second.via_derivative (f := fun t =>
    t-t^2/2+t^3/3-t^4/4+t^5/5-log (1+t)) (g := fun t => t^5/(1+t))
    (by simp) ?_ (fun t ht => by positivity) hx
  intro t ht
  have u := hasDerivAt_id' t
  have d2 := u.sub ((hasDerivAt_pow 2 t).div_const 2)
  have d3 := d2.add ((hasDerivAt_pow 3 t).div_const 3)
  have d4 := d3.sub ((hasDerivAt_pow 4 t).div_const 4)
  have d5 := d4.add ((hasDerivAt_pow 5 t).div_const 5)
  convert d5.sub ((u.const_add 1).log (by dsimp; positivity)) using 1
  norm_num
  field_simp
  ring

theorem correction_nn {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) : 0 ≤ correction x := by
  let u := 3*x/4
  have a : 0 ≤ u := by unfold u; positivity
  have b : u ≤ 1 := by unfold u; linarith
  have c := mul_le_of_le_one_right a b
  have d := mul_le_of_le_one_right (pow_nonneg a 3) b
  change 0 ≤ 3/4*(u/2-u^2/3+u^3/4-u^4/5)
  linarith only [a,c,d,pow_nonneg a 3]

theorem log_small {x : ℝ} (hx : 0 ≤ x) :
    log (1+3*x/4) ≤ x*(3/4-correction x) := by
  refine (exponent (show 0 ≤ 3*x/4 by positivity)).trans_eq ?_
  unfold correction
  ring

theorem log_big {x : ℝ} (hx : 0 ≤ x) :
    x*lower x ≤ log (1+3*x) := by
  have h := Second.log_big (show 0 ≤ 3*x/2 by positivity)
  rw [show 2*(3*x/2)=3*x by ring] at h
  refine le_trans (le_of_eq ?_) h
  unfold lower Second.lowlog
  field_simp
  ring

theorem exp_three_quarters : exp (3/4) ≤ 21171/10000 := by
  refine (Real.exp_bound' (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num) (n := 8) (by decide)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem fifth {x : ℝ} (hx : 0 ≤ x) :
    7389/1000*(1+x+x^2/2+x^3/6+x^4/24+x^5/120) ≤ exp (2+x) := by
  have a : 7389/1000 ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [exp_one_gt_d9]
  have t := sum_le_exp_of_nonneg hx 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  rw [exp_add]
  exact mul_le_mul a (by linarith only [t]) (by positivity) (exp_pos _).le

theorem ln3 : log 3 ≤ 1099/1000 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1099/1000) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem ln25 : log (5/2) ≤ 917/1000 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 917/1000) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem ln5 : log 5 ≤ 161/100 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 161/100) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_1192 : exp (1192/1000) < 3296/1000 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 192/1000)
    (by norm_num) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show (1192:ℝ)/1000=1+24/125 by norm_num,exp_add]
  exact lt_of_le_of_lt (mul_le_mul Real.exp_one_lt_d9.le h (exp_pos _).le
    (by norm_num)) (by norm_num)

theorem Hbound {K x : ℝ} (h : K*x=1) (hk : 0 < K)
    (hx : 0 ≤ x) (hu : x ≤ 1/3) : Beta.ceiling K 3 ≤ H x := by
  have e : 1/K=x := by rw [div_eq_iff hk.ne',mul_comm,h]
  have f : 1/(K+3)=x/(1+3*x) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [h]
  have a : 1/K^3=x^3 := by rw [← e,div_pow,one_pow]
  have b : x^3 ≤ x^2 / 3 := by linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  have c : x/(1+3*x) ≤ x-3*x^2/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [b]
  rw [Beta.ceiling,H,f,a,e]
  linarith only [c,b,sq_nonneg x]

end
end Prophet58.Third
