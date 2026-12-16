import Prophet58.BulkPeak

/-! A central-mass bound with an explicit correction. Keeping
the cubic term of the logarithm gives a remainder small enough to
use the same correction as for the harmonic entropy. -/
namespace Prophet58.Moment
noncomputable section
open Real Bulk

variable {x : ℝ}

theorem cubic_lo (hx : 0 ≤ x) :
    2*x/(2+x)+2*x^3/(3*(2+x)^3) ≤ log (1+x) := by
  apply sub_nonneg.mp
  refine Second.via_derivative (f := fun t =>
      log (1+t)-(2*t/(2+t)+2*t^3/(3*(2+t)^3)))
    (g := fun t => t^4/((1+t)*(2+t)^4)) (by norm_num) ?_ (fun t ht => by positivity) hx
  intro t ht
  have a := hasDerivAt_id' t
  have b := (a.const_mul 2).div (a.const_add 2) (by dsimp;positivity)
  have c := ((hasDerivAt_pow 3 t).const_mul 2).div
    (((a.const_add 2).pow 3).const_mul 3) (by dsimp;positivity)
  convert ((a.const_add 1).log (by dsimp;positivity)).sub (b.add c) using 1
  norm_num
  field_simp
  ring

def rest (x : ℝ) := 1/(12*x)-1/(120*x^3)

theorem increment_lo (hx : 0 < x) :
    1 + rest x - rest (x+1) ≤ (x+1/2)*log ((x+1)/x) := by
  have a := mul_le_mul_of_nonneg_left (cubic_lo (by positivity : 0 ≤ 1/x))
    (show 0 ≤ x+1/2 by positivity)
  rw [show (x+1)/x=1+1/x by field_simp]
  refine le_trans ?_ a
  apply sub_nonneg.mp
  have w : 0 < 2 + 1/x := by positivity
  have q : 0 < 2*x + 1 := by positivity
  let p := x*(x+1)
  have j : 0 < p := by unfold p; positivity
  have val : 0 ≤ (2*p^2+7*p+1)/(120*p^3*(2*x+1)^2) := by positivity
  refine val.trans_eq ?_
  unfold p rest
  field_simp
  ring

theorem adjusted {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    residual n - rest n ≤ residual k - rest k := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have a : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
    have b : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
    have c := increment_lo a
    rw [log_div (by positivity) a.ne'] at c
    unfold Bulk.residual
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) b.ne']
    linarith only [c]

theorem sample (m : ℕ) (hm : 4 ≤ m) :
    -log (399/1000) < residual m - 1/(12*m:ℝ) := by
  induction m,hm using Nat.le_induction with
  | base => push_cast; exact first_bound
  | succ m hm ih =>
    rw [Nat.cast_succ]
    exact ih.trans_le (residual_step (show 0 < m by omega)).2

theorem central (k m : ℕ) {a b h : ℝ} (hk : 0 < (k:ℝ)) (hm : 4 ≤ m)
    (hh : 0 < h) (ha : a=(k:ℝ)/(k+m:ℝ)) (hb : b=(m:ℝ)/(k+m:ℝ))
    (eh : (k:ℝ)*m*h^2=k+m) :
    peak k m a b ≤ 399/1000*h*exp (-((1/(k:ℝ)+1/m-1/(k+m:ℝ))/12-
      (1/(k:ℝ)^3+1/(m:ℝ)^3)/120)) := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ap : 0 < a := by rw [ha]; positivity
  have bp : 0 < b := by rw [hb]; positivity
  have cn : 0 < ((k+m).choose m:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m k))
  have hp : 0 < peak k m a b := by unfold peak;positivity
  rw [← log_le_log_iff hp (by positivity),log_peak k m hk mp hh ha hb eh,
    log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) hh.ne',log_exp]
  have v := adjusted (Nat.cast_pos.mp hk) (Nat.le_add_right k m)
  rw [Nat.cast_add] at v
  unfold rest at v
  have e := sample m hm
  have i : 0 ≤ 1/(120*((k:ℝ)+m)^3) := by positivity
  have j : 0 ≤ 1/(120*(m:ℝ)^3) := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at v i j e ⊢
  linarith only [e,v,i,j]

end
end Prophet58.Moment
