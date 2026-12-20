import Prophet58.ChannelPower

/-! Paying for a power without taking a moment of an unbounded
function at a visit. Only polynomials and a continuous extension of
the fee are integrated. -/
namespace Prophet58.Channel
noncomputable section
open MeasureTheory Set Threshold
variable {k m j : ℕ} {x c : ℝ}

theorem body_weight (j : ℕ) (hc : c < 1) (hx : x ∈ unit) :
    (1-x)^j * body j c x ≤ x^(j+1) := by
  let d := max (1-c) (1-x)
  have dp : 0 < d := lt_of_lt_of_le (sub_pos.mpr hc) (le_max_left _ _)
  have t : (1-x)*(x/d) ≤ x := by
    rw [←mul_div_assoc,div_le_iff₀ dp,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hx.1
  have p : 0 ≤ (1-x)*(x/d) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (div_nonneg hx.1 dp.le)
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p t j) hx.1
  rw [mul_pow] at h
  rw [body,mul_left_comm,pow_succ']
  exact h

theorem shift_weight (hc : c < 1) (hj : j ≤ m+1) (hx : x ∈ unit) :
    Beta.dens k (m+1) x * body j c x ≤ Beta.dens (k+j+1) (m+1-j) x := by
  have p : 0 ≤ x^k*(1-x)^(m+1-j) :=
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have h := mul_le_mul_of_nonneg_left (body_weight j hc hx) p
  unfold Beta.dens
  rw [show k+j+1=k+(j+1) by omega,pow_add x]
  have e : (1-x)^(m+1) = (1-x)^(m+1-j)*(1-x)^j := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  rw [e]
  linarith only [h]

def moment (k m j : ℕ) :=
  ((k:ℝ)+m+3)*Beta.norm k (m+1)/Beta.norm (k+j+1) (m+1-j)

theorem pool_bound (hc : c < 1) (hj : j ≤ m+1) :
    aggregate k m (body j c) ≤ moment k m j := by
  have a : (∫ x in (0:ℝ)..1, Beta.dens k (m+1) x * body j c x) ≤
      Beta.mass (k+j+1) (m+1-j) :=
    intervalIntegral.integral_mono_on zero_le_one
      (((dens_cont _ _).mul (body_continuous j hc)).intervalIntegrable _ _)
      ((dens_cont _ _).intervalIntegrable _ _)
      (fun _ hx => shift_weight hc hj hx)
  have t := mul_le_mul_of_nonneg_left a (norm_pos k (m+1)).le
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (k:ℝ)+m+3)).trans_eq ?_
  rw [moment,eq_div_iff (norm_pos _ _).ne',mul_assoc,mul_assoc,
    mul_comm (Beta.mass _ _),Beta.normalized,mul_one]

theorem pay_bound (C : Calibration k m) (hj : j ≤ m+1) :
    sumFee (pay j) C.t ≤ val (k+1) (k+m+3)*moment k m j := by
  apply (pooled_pay C j).trans
  exact mul_le_mul_of_nonneg_left (pool_bound C.support.2 hj)
    (val_lower (fun L => div_nonneg (online_nonnegative _ _ _)
      (L.positive.le.trans (prophet_min L _ _))))

theorem moment_positive (k m j : ℕ) : 0 < moment k m j :=
  div_pos (mul_pos (by positivity) (norm_pos _ _)) (norm_pos _ _)

theorem moment_zero (k m : ℕ) : moment k m 0 = (k:ℝ)+1 := by
  have h := Beta.left_coeff k (m+1)
  rw [Nat.cast_succ,show (k:ℝ)+(m+1)+2=k+m+3 by ring] at h
  simp only [moment,Nat.add_zero,Nat.sub_zero]
  rw [div_eq_iff (norm_pos _ _).ne',← h,mul_comm]

theorem moment_step (hj : j+1 ≤ m+1) :
    moment k m (j+1) = moment k m j * (((k:ℝ)+1+(j+1))/((m:ℝ)+2-(j+1))) := by
  let a := k+j+1
  let b := m+1-(j+1)
  have p : 0 < (b:ℝ)+1 := by positivity
  have q : 0 < (a:ℝ)+1 := by positivity
  have hb : b+1=m+1-j := by unfold b;omega
  have ha : a+1=k+(j+1)+1 := by unfold a;omega
  have e : Beta.norm (a+1) b * ((a:ℝ)+1) =
      Beta.norm a (b+1) * ((b:ℝ)+1) := by
    rw [Beta.left_coeff,Beta.coefficient]
  have ua : (k:ℝ)+1+(j+1) = (a:ℝ)+1 := by unfold a;push_cast;ring
  have ub : (m:ℝ)+2-(j+1) = (b:ℝ)+1 := by
    unfold b
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [ua,ub,moment,moment,←hb,←ha]
  change _ / Beta.norm (a+1) b = _ / Beta.norm a (b+1) * _
  have h₁ := norm_pos (a+1) b
  have h₂ := norm_pos a (b+1)
  field_simp
  linarith only [congrArg (fun t : ℝ => ((k:ℝ)+m+3)*Beta.norm k (m+1)*t) e]

end
end Prophet58.Channel
