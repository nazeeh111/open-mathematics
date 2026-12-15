import Prophet58.PairLog

/-! Elementary bounds for the three-choice entropy comparison. -/
namespace Prophet58.Triple
noncomputable section
open Real

def B (x : ℝ) := 1+3*x
def R (x : ℝ) := 1+2*x
def price (x : ℝ) := B x/(3*x)*(log (B x)+log (R x))
def poly (x u : ℝ) :=
  (3*x+1/4)^3+3*(3*x+1/4)^2+9/2*(1+x)*(3*x+1/4)+27/8*(1+2*x-u)

theorem ln4 : log 4 ≤ 1387/1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1387/1000 by norm_num) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_1447 : 425/100 ≤ exp (1447/1000) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1447/1000 by norm_num) 12)
  norm_num [Finset.sum_range_succ,Nat.factorial]

variable {x : ℝ} {M : ℕ}

theorem price_bounds (hx : 0 < x) (hu : x ≤ 1/189) :
    0 < price x ∧ price x ≤ 5/3+3*x := by
  have hb : 1 < B x := lt_add_of_pos_right _ (by positivity)
  have hr : 1 < R x := lt_add_of_pos_right _ (by positivity)
  have t : 0 < B x := lt_trans zero_lt_one hb
  constructor
  · exact mul_pos (div_pos t (by positivity)) (add_pos (log_pos hb) (log_pos hr))
  rw [price,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left (add_le_add
    (Pair.log_upper (show 0 ≤ 3*x by positivity))
    (Pair.log_upper (show 0 ≤ 2*x by positivity))) t.le
  have u : x^3 ≤ x^2/189 := by
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  have v : x^4 ≤ x^3/189 := by
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hx.le 3)]
  unfold B at a ⊢
  unfold R
  linarith only [a,u,v,sq_nonneg x,pow_nonneg hx.le 3]

theorem main_log (hx : 0 < x) (hu : x ≤ 1/189) (he : (M:ℝ)*x = 1) :
    3+44/10*x ≤ (M+3:ℝ)*log (B x) := by
  have e := mul_le_mul_of_nonneg_left (Pair.log_lower (show 0 ≤ 3*x by positivity))
    (show (0:ℝ) ≤ M+3 by positivity)
  have g : (M:ℝ)*x^2 = x := by linear_combination x*he
  unfold B
  linarith only [e,he,g,mul_le_mul_of_nonneg_left hu hx.le,hx]

theorem other_log (hx : 0 < x) (he : (M:ℝ)*x = 1) :
    1353/10000 ≤ ((R x)^M)⁻¹ := by
  have h : R x ≤ exp (2*x) := by unfold R;linarith only [add_one_le_exp (2*x)]
  have e := pow_le_pow_left₀ (by unfold R;positivity : 0 ≤ R x) h M
  rw [← exp_nat_mul,show (M:ℝ)*(2*x)=1+1 by linarith only [he],exp_add] at e
  rw [← one_div,le_div_iff₀ (show (0:ℝ) < (R x)^M by unfold R;positivity)]
  have g := mul_self_le_mul_self (exp_pos 1).le exp_one_lt_d9.le
  linarith only [g,e]

theorem poly_le (hx : 0 < x) (hu : x ≤ 1/189) (he : (M:ℝ)*x = 1) :
    poly x ((R x)^M)⁻¹ ≤ exp (1447/1000+32/5*x) := by
  rw [exp_add]
  have e := mul_le_mul exp_1447 (add_one_le_exp (32/5*x))
    (by positivity) (exp_pos _).le
  refine le_trans ?_ e
  unfold poly
  linarith only [other_log hx he,hx,mul_le_mul_of_nonneg_left hu hx.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg x)]

theorem ceiling {M : ℝ} (h : 189 ≤ M) : Beta.ceiling 3 M ≤ 473/1000 := by
  have a : 0 < M := by linarith
  have b : 1/(3+M) ≤ 1/M := one_div_le_one_div_of_le a (by linarith)
  have c : 1/M^3 ≤ 1/189^3 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h 3)
  unfold Beta.ceiling
  linarith only [b,c]

end
end Prophet58.Triple
