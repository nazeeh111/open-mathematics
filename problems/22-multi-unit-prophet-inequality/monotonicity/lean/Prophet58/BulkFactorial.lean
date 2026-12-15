import Prophet58.LogSandwich
import Prophet58.Reference

/-! Factorial estimates for the central binomial mass. A finite
comparison with the fourth term suffices, without a limiting constant. -/
namespace Prophet58.Bulk
noncomputable section
open Real

variable {x : ℝ} {n : ℕ}

theorem sharp_log_lo (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x) := by
  apply sub_nonneg.mp
  refine Second.via_derivative (f := fun t => log (1+t)-2*t/(2+t))
    (g := fun t => t^2/((1+t)*(2+t)^2)) (by simp) ?_ (fun t ht => by positivity) hx
  intro t ht
  have a := hasDerivAt_id' t
  convert ((a.const_add 1).log (by dsimp;positivity)).sub
    ((a.const_mul 2).div (a.const_add 2) (by dsimp;positivity)) using 1
  norm_num
  field_simp
  ring

theorem sharp_log_hi (hx : 0 ≤ x) :
    log (1+x) ≤ 2*x/(2+x)+x^3/(6*(1+x)*(2+x)) := by
  apply sub_nonneg.mp
  refine Second.via_derivative (f := fun t =>
      2*t/(2+t)+t^3/(6*(1+t)*(2+t))-log (1+t))
    (g := fun t => t^4/(6*(1+t)^2*(2+t)^2)) (by simp) ?_ (fun t ht => by positivity) hx
  intro t ht
  have a := hasDerivAt_id' t
  have b := (a.const_mul 2).div (a.const_add 2) (by dsimp;positivity)
  have c := (hasDerivAt_pow 3 t).div
    (((a.const_add 1).const_mul 6).mul (a.const_add 2)) (by dsimp;positivity)
  convert (b.add c).sub ((a.const_add 1).log (by dsimp;positivity)) using 1
  norm_num
  field_simp
  ring

theorem increment (hx : 0 < x) :
    1 ≤ (x+1/2)*log ((x+1)/x) ∧
    (x+1/2)*log ((x+1)/x) ≤ 1+1/(12*x)-1/(12*(x+1)) := by
  have a := mul_le_mul_of_nonneg_left (sharp_log_lo (by positivity : 0 ≤ 1/x))
    (show 0 ≤ x+1/2 by positivity)
  have b := mul_le_mul_of_nonneg_left (sharp_log_hi (by positivity : 0 ≤ 1/x))
    (show 0 ≤ x+1/2 by positivity)
  rw [show (x+1)/x=1+1/x by field_simp]
  constructor
  · refine le_trans (le_of_eq ?_) a
    field_simp
    ring
  refine b.trans_eq ?_
  field_simp
  ring

def residual (n : ℕ) :=
  log (n.factorial:ℝ)+(n:ℝ)-((n:ℝ)+1/2)*log n

theorem residual_step (h : 0 < n) :
    residual (n+1) ≤ residual n ∧
    residual n - 1/(12*n:ℝ) ≤ residual (n+1) - 1/(12*((n:ℝ)+1)) := by
  have a : 0 < (n:ℝ) := by exact_mod_cast h
  have b : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have c := increment a
  rw [log_div (by positivity) a.ne'] at c
  unfold residual
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) b.ne']
  constructor <;>linarith only [c.1,c.2]

theorem residual_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    residual n ≤ residual m := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (residual_step (hm.trans_le hn)).1.trans ih

theorem exp_sample : (64/3)/(399/1000) < exp (191/48) := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 191/48 by norm_num) 16
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem first_bound : -log (399/1000) < residual 4-1/(12*(4:ℝ)) := by
  have h := (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < (64/3)/(399/1000))).mpr exp_sample
  rw [log_div (by norm_num) (by norm_num),
      show (64/3:ℝ)=2^6/3 by norm_num,log_div (by norm_num) (by norm_num),log_pow] at h
  have a : log 24 = log 3+3*log 2 := by
    rw [show (24:ℝ)=3*2^3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  have b : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  norm_num [residual,Nat.factorial] at h ⊢
  linarith only [h,a,b]

theorem residual_lower (hn : 4 ≤ n) : -log (399/1000) < residual n := by
  have h : -log (399/1000) < residual n - 1/(12*n:ℝ) := by
    induction n,hn using Nat.le_induction with
    | base => push_cast;exact first_bound
    | succ n hn ih =>
      rw [Nat.cast_succ]
      exact ih.trans_le (residual_step (show 0 < n by omega)).2
  exact h.trans_le (sub_le_self _ (by positivity))

end
end Prophet58.Bulk
