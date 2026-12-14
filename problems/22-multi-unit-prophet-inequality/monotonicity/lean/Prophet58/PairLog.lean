import Prophet58.ThirdLog
import Prophet58.PriceTwo

/-!
Estimates for the two-selection stopped moment with M ≥ 254
rejections. The small parameter is x = 1/M.
-/
namespace Prophet58.Pair
noncomputable section
open Real

def B (x : ℝ) := 1+2*x
def R (x : ℝ) := 1+9*x/4
def price (x : ℝ) := B x/(2*x)*(log (B x)+log (R x))
def poly (x u : ℝ) := (2*x+1/5)^2+2*(2*x+1/5)+64/81*(u-1+9/4)

theorem log_lower {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2 ≤ log (1+x) := by
  apply sub_nonneg.mp
  refine Second.via_derivative (f := fun t => log (1+t)-(t-t^2/2))
    (g := fun t => t^2/(1+t)) (by simp) ?_ (fun t ht => by positivity) hx
  intro t ht
  have u := hasDerivAt_id' t
  convert ((u.const_add 1).log (by dsimp;positivity)).sub
    (u.sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
  norm_num
  field_simp
  ring

theorem log_upper {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  have h := Second.log_small (show 0 ≤ 2*x by positivity)
  rw [show 2*x/2=x by ring,Second.correction] at h
  linarith only [h]

theorem exp_224 : exp (-(224/100)) ≤ 1065/10000 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 224/100 by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem exp_414 : 1512/1000 ≤ exp (414/1000) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 414/1000 by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

variable {x : ℝ} {M : ℕ}

theorem price_bounds (hx : 0 < x) (hu : x ≤ 1/254) :
    0 < price x ∧ price x ≤ 2125/1000+21/10*x := by
  have hb : 1 < B x := lt_add_of_pos_right _ (by positivity)
  have hr : 1 < R x := lt_add_of_pos_right _ (by positivity)
  have t : 0 < B x := lt_trans zero_lt_one hb
  constructor
  · exact mul_pos (div_pos t (by positivity)) (add_pos (log_pos hb) (log_pos hr))
  rw [price,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left (add_le_add (log_upper (show 0 ≤ 2*x by positivity))
    (log_upper (show 0 ≤ 9*x/4 by positivity))) t.le
  have u : x^3 ≤ x^2/254 := by
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  have v : x^4 ≤ x^3/254 := by
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hx.le 3)]
  unfold B at a ⊢
  unfold R
  linarith only [a,u,v,sq_nonneg x,pow_nonneg hx.le 3]

theorem main_log (hx : 0 < x) (hu : x ≤ 1/254) (he : (M:ℝ)*x = 1) :
    2+198/100*x ≤ (M+2:ℝ)*log (B x) := by
  have e := mul_le_mul_of_nonneg_left (log_lower (show 0 ≤ 2*x by positivity))
    (show (0:ℝ) ≤ M+2 by positivity)
  have g : (M:ℝ)*x^2 = x := by linear_combination x*he
  unfold B
  linarith only [e,he,g,mul_le_mul_of_nonneg_left hu hx.le,hx]

theorem other_log (hx : 0 < x) (hu : x ≤ 1/254) (he : (M:ℝ)*x = 1) :
    ((R x)^M)⁻¹ ≤ 1065/10000 := by
  have e := mul_le_mul_of_nonneg_left (log_lower (show 0 ≤ 9*x/4 by positivity))
    (Nat.cast_nonneg (α := ℝ) M)
  have g : (M:ℝ)*x^2 = x := by linear_combination x*he
  have h : 224/100 ≤ M*log (R x) := by
    unfold R
    linarith only [e,he,g,hu]
  have u := exp_le_exp.mpr (neg_le_neg h)
  rw [exp_neg,exp_nat_mul,exp_log (show 0 < R x by unfold R; positivity)] at u
  exact u.trans exp_224

theorem poly_le (hx : 0 < x) (hu : x ≤ 1/254) (he : (M:ℝ)*x = 1) :
    poly x ((R x)^M)⁻¹ ≤ exp (414/1000+32/10*x) := by
  rw [exp_add]
  have e := mul_le_mul exp_414 (add_one_le_exp (32/10*x))
    (by positivity) (exp_pos _).le
  refine le_trans ?_ e
  unfold poly
  linarith only [other_log hx hu he,hx,mul_le_mul_of_nonneg_left hu hx.le]

theorem ceiling {K : ℝ} (h : 254 ≤ K) : Beta.ceiling 2 K ≤ 46/100 := by
  have a : 0 < K := by linarith
  have b : 1/(2+K) ≤ 1/K := one_div_le_one_div_of_le a (by linarith)
  have c : 1/K^3 ≤ 1/254^3 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h 3)
  unfold Beta.ceiling
  linarith only [b,c]

end
end Prophet58.Pair
