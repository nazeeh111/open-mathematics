import Prophet58.BulkFactorial

/-! Central mass of a binomial with integral mean. -/
namespace Prophet58.Bulk
noncomputable section
open Real

def peak (k m : ℕ) (a b : ℝ) := ((k+m).choose m:ℝ)*a^k*b^m

theorem peak_flip (k m : ℕ) (a b : ℝ) : peak m k b a = peak k m a b := by
  rw [peak,peak,Nat.add_comm m k,Nat.choose_symm_add (a := k) (b := m),mul_right_comm]

theorem log_peak (k m : ℕ) {a b h : ℝ} (hk : 0 < (k:ℝ)) (hm : 0 < (m:ℝ))
    (hh : 0 < h) (ha : a=(k:ℝ)/(k+m:ℝ)) (hb : b=(m:ℝ)/(k+m:ℝ))
    (eh : (k:ℝ)*m*h^2=k+m) :
    log (peak k m a b) = residual (k+m)-residual k-residual m+log h := by
  have cn : 0 < ((k+m).choose m:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m k))
  have kf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have mf : 0 < (m.factorial:ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have f : ((k+m).factorial:ℝ) =
      ((k+m).choose m:ℝ)*(k.factorial:ℝ)*(m.factorial:ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k m).symm
  have e := congrArg log eh
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul hk.ne' hm.ne'] at e
  have ap : 0 < a := by rw [ha]; positivity
  have bp : 0 < b := by rw [hb]; positivity
  rw [peak,log_mul (by positivity) (by positivity),log_mul cn.ne' (by positivity),
    log_pow,log_pow,ha,hb,log_div hk.ne' (by positivity),log_div hm.ne' (by positivity)]
  unfold residual
  rw [f,log_mul (by positivity) mf.ne',log_mul cn.ne' kf.ne',Nat.cast_add]
  push_cast at e
  linarith only [e]

theorem peak_bound (k m : ℕ) {a b h : ℝ} (hk : 0 < (k:ℝ)) (hm : 4 ≤ m)
    (hh : 0 < h) (ha : a=(k:ℝ)/(k+m:ℝ)) (hb : b=(m:ℝ)/(k+m:ℝ))
    (eh : (k:ℝ)*m*h^2=k+m) :
    peak k m a b ≤ 399/1000*h := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ap : 0 < a := by rw [ha]; positivity
  have bp : 0 < b := by rw [hb]; positivity
  have cn : 0 < ((k+m).choose m:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m k))
  have hp : 0 < peak k m a b := by unfold peak;positivity
  rw [← log_le_log_iff hp (by positivity),log_peak k m hk mp hh ha hb eh,
    log_mul (by norm_num) hh.ne']
  have v := residual_anti (Nat.cast_pos.mp hk) (Nat.le_add_right k m)
  linarith only [v,residual_lower hm]

end
end Prophet58.Bulk
