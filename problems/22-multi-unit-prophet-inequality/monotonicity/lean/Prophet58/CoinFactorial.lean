import Prophet58.BulkPeak

/-! Keep a finite-variance correction in the factorial estimate. -/
namespace Prophet58.Coin
noncomputable section
open Bulk Real

theorem log_cubic {x : ℝ} (hx : 0 ≤ x) :
    2*x/(2+x)+2/3*(x/(2+x))^3 ≤ log (1+x) := by
  apply sub_nonneg.mp
  refine Second.via_derivative
    (f := fun t => log (1+t) - (2*t/(2+t)+2/3*(t/(2+t))^3))
    (g := fun t => t^4/((1+t)*(2+t)^4)) (by norm_num)
    ?_ (fun t ht => by positivity) hx
  intro t ht
  have a := hasDerivAt_id' t
  have c := (a.const_mul 2).div (a.const_add 2) (by dsimp;positivity)
  have d := ((a.div (a.const_add 2) (by dsimp;positivity)).pow 3).const_mul (2/3)
  convert ((a.const_add 1).log (by dsimp;positivity)).sub (c.add d) using 1
  norm_num
  field_simp
  ring

theorem log_increment {x : ℝ} (hx : 2 ≤ x) :
    1 + 2/(25*x) - 2/(25*(x+1)) ≤ (x+1/2)*log ((x+1)/x) := by
  have xp : 0 < x := by linarith only [hx]
  rw [show (x+1)/x=1+1/x by field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_cubic (by positivity : 0 ≤ 1/x))
    (by positivity : 0 ≤ x+1/2))
  have h := mul_nonneg (sub_nonneg.mpr hx) (by positivity : 0 ≤ x+3)
  rw [← sub_nonneg]
  refine le_trans (div_nonneg h (by positivity :
    0 ≤ 75*x*(x+1)*(2*x+1)^2)) (le_of_eq ?_)
  field_simp
  ring

theorem corrected_step {n : ℕ} (hn : 2 ≤ n) :
    residual (n+1) - 2/(25*((n:ℝ)+1)) ≤ residual n - 2/(25*(n:ℝ)) := by
  have a : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have c := log_increment (by exact_mod_cast hn : (2:ℝ) ≤ n)
  rw [log_div (by positivity) a.ne'] at c
  unfold Bulk.residual
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) b.ne']
  linarith only [c]

theorem corrected_anti {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) :
    residual n - 2/(25*(n:ℝ)) ≤ residual m - 2/(25*(m:ℝ)) := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [Nat.cast_succ]
    exact (corrected_step (hm.trans hn)).trans ih

theorem small_log : -log (399/1000) < 92/100 := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 92/100 by norm_num) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [← log_inv,log_lt_iff_lt_exp (by norm_num)]
  linarith only [h]

theorem residual_sharp {n : ℕ} (hn : 0 < n) :
    -log (399/1000) + 2/(25*(n:ℝ)) ≤ residual n := by
  by_cases hu : 4 ≤ n
  · have v : -log (399/1000) < residual n - 1/(12*n:ℝ) := by
      induction n,hu using Nat.le_induction with
      | base => push_cast;exact first_bound
      | succ n hn' ih =>
        rw [Nat.cast_succ]
        exact (ih (by omega)).trans_le (residual_step (show 0 < n by omega)).2
    have a : 0 < (n:ℝ) := by positivity
    have b : 2/(25*(n:ℝ)) ≤ 1/(12*(n:ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [a]
    linarith only [v,b]
  by_cases k : 2 ≤ n
  · have h := corrected_anti k (by omega : n ≤ 4)
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,first_bound]
  have h : n=1 := by omega
  subst n
  norm_num [Bulk.residual,Nat.factorial]
  linarith only [small_log]

theorem residual_pair {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    residual (k+m) - residual k - residual m ≤
      log (399/1000) - 3/50*((k:ℝ)+m)/(k*m:ℝ) := by
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have g : 3/50*((k:ℝ)+m)/(k*m:ℝ) ≤
      2/(25*(k:ℝ)) + 2/(25*(m:ℝ)) - 2/(25*((k:ℝ)+m)) := by
    rw [← sub_nonneg]
    refine le_trans (div_nonneg (sq_nonneg ((k:ℝ)-m))
      (by positivity : 0 ≤ 50*(k:ℝ)*m*(k+m))) (le_of_eq ?_)
    field_simp
    ring
  have e := corrected_anti hk (Nat.le_add_right k m)
  rw [Nat.cast_add] at e
  linarith only [e,residual_sharp hm,g]

end
end Prophet58.Coin
