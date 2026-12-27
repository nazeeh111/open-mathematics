import Prophet58.BoundarySeparator
import Prophet58.PairLog

/-! A tilted binomial tail at the upper cutoff. -/
namespace Prophet58.Lag
noncomputable section
open Real Geom
set_option maxHeartbeats 700000
variable {u v q : ℝ} {k m : ℕ}

theorem race_le (hq : 0 ≤ q) (hu : q ≤ 1)
    (a : 1 ≤ u) (b : 0 ≤ v) (c : q*u+(1-q)*v ≤ u*v) (j l : ℕ) :
    overrun q j l ≤ v^j*u^l := by
  have up := zero_le_one.trans a
  induction j generalizing l with
  | zero => rw [overrun,pow_zero,one_mul]; exact one_le_pow₀ a
  | succ j ih =>
    induction l with
    | zero => rw [overrun]; positivity
    | succ l ir =>
      rw [overrun]
      apply (mix_mono hq hu (ih (l+1)) ir).trans
      have t := mul_le_mul_of_nonneg_left c (show 0 ≤ v^j*u^l by positivity)
      rw [mix,pow_succ u l,pow_succ v j]
      linarith only [t]

theorem log_minus (h : 0 ≤ v) (b : v < 1) :
    log (1-v) ≤ -v-v^2/2 := by
  have a := Real.log_le_sub_one_of_pos (mul_pos (sub_pos.mpr b) (by positivity : 0 < 1+v))
  rw [log_mul (sub_pos.mpr b).ne' (by positivity)] at a
  linarith only [a,Pair.log_lower h]

theorem exponent (k m : ℕ) (h : 0 ≤ u) (b : 0 ≤ v) (a : v < 1)
    (first : (k:ℝ)*u=m*v)
    (second : (k:ℝ)*u^2+m*v^2=49/4)
    (third : (k:ℝ)*u^3 ≤ 3/8) :
    (1-v)^m*(1+u)^k ≤ 1/400 := by
  have A := mul_le_mul_of_nonneg_left (Pair.log_upper h) (Nat.cast_nonneg (α:=ℝ) k)
  have B := mul_le_mul_of_nonneg_left (log_minus b a) (Nat.cast_nonneg (α:=ℝ) m)
  have t : log ((1-v)^m*(1+u)^k) ≤ -6 := by
    have s := sub_pos.mpr a
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    linarith only [A,B,first,second,third]
  have r : 400 ≤ exp 6 := by
    have z : (2718/1000:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
    rw [show (6:ℝ)=(6:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (400:ℝ) ≤ (2718/1000:ℝ)^6)
      (pow_le_pow_left₀ (by norm_num) z 6)
  have s := sub_pos.mpr a
  refine ((log_le_iff_le_exp (by positivity)).mp t).trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) r

theorem at_cutoff (k m : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) (a : v < 1)
    (first : ((k:ℝ)+1)*u=((m:ℝ)+2)*v)
    (second : ((k:ℝ)+1)*u^2+((m:ℝ)+2)*v^2=49/4)
    (third : ((k:ℝ)+1)*u^3 ≤ 3/8)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (tilt : (1-q)*(1+u)+q*(1-v) ≤ (1+u)*(1-v)) :
    Calibration.betaTail k (m+2) q ≤ 1/400 := by
  rw [beta_binomial,show k+(m+2)+1=(m+2+1)+(k+1)-1 by omega,
    ← overrun_formula _ _ _ (by omega)]
  refine (race_le (sub_nonneg.mpr hq') (sub_le_self _ hq)
    (le_add_of_nonneg_right hu) (sub_nonneg.mpr a.le)
    (by rw [sub_sub_cancel];exact tilt) _ _).trans ?_
  have z := exponent (k+1) (m+2) hu hv a (by push_cast;exact first)
    (by push_cast;exact second) (by push_cast;exact third)
  have s := sub_pos.mpr a
  rw [pow_succ (1-v) (m+2),mul_right_comm]
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hv)).trans z

end
end Prophet58.Lag
