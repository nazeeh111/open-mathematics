import Prophet58.HeatRadius
import Prophet58.LogSandwich

/-! Rational bounds on the initial value and the remaining margin. -/
namespace Prophet58.Heat
noncomputable section
open Real

variable {a h v c : ℝ}

theorem log_upper (hv : 0 < v) (u : v ≤ 142/1000) : log (324*v) ≤ 385/100 := by
  rw [log_le_iff_le_exp (by positivity),show (385:ℝ)/100=(4:ℕ)*1+(-15/100:ℝ)
    by norm_num,exp_add,exp_nat_mul]
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith only [exp_one_gt_d9] : 2718/1000 ≤ exp 1) 4
  have e := mul_le_mul t (add_one_le_exp (-15/100)) (by norm_num) (by positivity)
  linarith only [u,e]

theorem init_width (ha : 0 < a) (hb : a < 1)
    (hh : 0 < h) (hu : h ≤ 1/50)
    (hv : v ≤ 1/324+mult a h*(7/54+2*a*h^2)) :
    v ≤ 142/1000 ∧
    2/5*√v ≤ 14575/100000+216/1000*((1-a)*h)+117/100*a*h^2 := by
  have b := (mult_bounds ha hb hh hu).2.1
  have pos := sub_pos.mpr hb
  have x : 7/54+2*a*h^2 ≤ 7/54+2*(1/50:ℝ)^2 := by
    linarith only [mul_le_of_le_one_left (sq_nonneg h) hb.le,pow_le_pow_left₀ hh.le hu 2]
  constructor
  · linarith only [hv,mul_le_mul b x (by positivity) (by norm_num)]
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2/5),sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have j := mul_le_mul_of_nonneg_right b (mul_nonneg ha.le (sq_nonneg h))
  unfold mult at hv j
  linarith only [hv,j,sq_nonneg (216/1000*((1-a)*h)+117/100*a*h^2),
    mul_nonneg pos.le hh.le,mul_nonneg ha.le (sq_nonneg h)]

theorem root_cost (ha : 0 < a) (hb : a < 1)
    (hh : 0 < h) (hu : h ≤ 1/50) (hp : 0 < v)
    (hv : v ≤ 1/324+mult a h*(7/54+2*a*h^2)) :
    2/5*√v + reserve h (a*mult a h) v + 49/1000*((1-a)*h) ≤
      14575/100000+265/1000*((1-a)*h)+15785/100000*h+
        (6/10+7371/1000*a)*h^2 := by
  have u := init_width ha hb hh hu hv
  have l := mul_le_mul_of_nonneg_left (log_upper hp u.1) hh.le
  have b := mult_bounds ha hb hh hu
  have pm := (by norm_num : (0:ℝ)<1).trans_le b.1
  have d : 18 - 1/√v ≤ 18 := sub_le_self _ (by positivity)
  have f := mul_le_mul_of_nonneg_left d
    (show 0 ≤ 2*coeff (a*mult a h)*h^2 by unfold coeff;positivity)
  have g := mul_le_mul_of_nonneg_left b.2.1 (by positivity : 0 ≤ a*h^2)
  unfold reserve
  unfold coeff at f ⊢
  linarith only [u.2,l,f,g]

theorem slack (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1/50) :
    69/10000-32/100*h+
      (14575/100000+265/1000*((1-a)*h)+15785/100000*h+
        (6/10+7371/1000*a)*h^2)
    ≤ 15265/100000+1175/10000*((1-a)*h)-103/1000*h^2 := by
  linarith only [mul_le_mul_of_nonneg_left hu hh.le,
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha.le hh.le),mul_pos ha hh,hh]

end
end Prophet58.Heat
