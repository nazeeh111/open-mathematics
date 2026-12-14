import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Elementary log and exponential inequalities for the two-rejection proof. -/

namespace Prophet58.Second
noncomputable section
open Real Set

theorem via_derivative {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (g t) t) (hg : ∀ t, 0 ≤ t → 0 ≤ g t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have c : ContinuousOn f (Ici 0) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have m : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) c
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hg t (interior_subset ht)
  exact hz.ge.trans (m left_mem_Ici hx hx)

def correction (x : ℝ) := x/8-x^2/24
def lowlog (x : ℝ) := 2/(1+x) + 2*x^2/(3*(1+x)^3)

theorem log_small {x : ℝ} (hx : 0 ≤ x) :
    log (1+x/2) ≤ x*(1/2-correction x) := by
  apply sub_nonneg.mp
  refine via_derivative (f := fun t => t*(1/2-correction t)-log (1+t/2))
    (g := fun t => t^3/(8*(t+2))) (by simp) ?_ (fun t ht => by positivity) hx
  intro t ht
  have u := hasDerivAt_id' t
  have d := (u.div_const 8).sub ((hasDerivAt_pow 2 t).div_const 24)
  unfold correction
  convert (u.mul (d.const_sub (1/2))).sub (((u.div_const 2).const_add 1).log
    (by dsimp; positivity)) using 1
  norm_num
  field_simp
  ring

theorem log_big {x : ℝ} (hx : 0 ≤ x) :
    x*lowlog x ≤ log (1+2*x) := by
  apply sub_nonneg.mp
  refine via_derivative (f := fun t => log (1+2*t) - t*lowlog t)
    (g := fun t => 2*t^4/((1+2*t)*(1+t)^4)) (by simp)
    ?_ (fun t ht => by positivity) hx
  intro t ht
  have u := hasDerivAt_id' t
  have a := u.const_add 1
  have e := (hasDerivAt_const t (2:ℝ)).div a (by dsimp; positivity)
  have d := ((hasDerivAt_pow 2 t).const_mul 2).div ((a.pow 3).const_mul 3)
    (by dsimp; positivity)
  unfold lowlog
  convert (((u.const_mul 2).const_add 1).log (by dsimp; positivity)).sub
    (u.mul (e.add d)) using 1
  norm_num
  field_simp
  ring

theorem exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1-x+x^2/2 := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have a : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
  nlinarith [mul_le_mul_of_nonneg_left h a, sq_nonneg (x^2)]

theorem exp_cubic {x : ℝ} (hx : 0 ≤ x) :
    (2718/1000)*(1+x+x^2/2+x^3/6) ≤ exp (1+x) := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [exp_add]
  exact mul_le_mul (by linarith [Real.exp_one_gt_d9]) (by linarith only [h])
    (by positivity) (exp_pos _).le

theorem exp_half : exp (1/2) ≤ 1649/1000 := by
  have e : exp (1/2)^2 = exp 1 := by
    rw [sq,← exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
  nlinarith only [Real.exp_one_lt_d9,e,exp_pos (1/2)]

theorem log_three : log 3 ≤ 11/10 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 11/10) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem log_four : log 4 ≤ 1387/1000 := by
  rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

theorem log_six : log 6 ≤ 9/5 := by
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,log_three]

theorem exp_small : exp (1167/1000) < 81/25 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 167/1000)
    (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show (1167:ℝ)/1000=1+167/1000 by norm_num,exp_add]
  exact lt_of_le_of_lt (mul_le_mul Real.exp_one_lt_d9.le h (exp_pos _).le
    (by norm_num)) (by norm_num)

end
end Prophet58.Second
