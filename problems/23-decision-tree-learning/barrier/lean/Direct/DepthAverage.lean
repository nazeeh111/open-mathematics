import Direct.DepthPoint
import Direct.DepthExact

/-! A bound for the mean number of sufficient reasons, and a strict
gap from a proposed lower bound at every input, for every depth at least three. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Point

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {d n : ℕ} {b : Bool}

def limit (n : ℕ) : ℕ := 2^(2^(n+1))

theorem twice (n : ℕ) : limit (n+1) = limit n ^ 2 := by
  rw [limit,limit,pow_succ 2 (n+1),pow_mul]

theorem large (n : ℕ) : (4:ℝ) ≤ limit n := by
  induction n with
  | zero => norm_num [limit]
  | succ n ih => rw [twice,Nat.cast_pow];nlinarith

theorem bound_half (n : ℕ) : 2*best half (n+3) ≤ limit n := by
  induction n with
  | zero => norm_num [best,half,limit,max_def]
  | succ n ih =>
    have lo := best_nonneg (w := half) (by intro;norm_num [half]) (n+3)
    rw [twice,Nat.cast_pow,Nat.succ_add,best]
    change 2*max (best half (n+3)+1/2)
      (best half (n+3)^2+(1/2+1/2)*best half (n+3)) ≤ (limit n:ℝ)^2
    have h := large n
    rcases max_choice (best half (n+3)+1/2)
        (best half (n+3)^2+(1/2+1/2)*best half (n+3)) with l|l
    · rw [l]; nlinarith
    rw [l]
    nlinarith

theorem one_cost (r : Realized (n+3) f) (b : Bool) :
    2*Selector.weight half f b ≤ limit n := by
  by_cases avoid : Avoid f b
  · have h := upper I half (by intro; norm_num [half]) le_rfl (n+3)
      r avoid (all_valid f b)
    exact le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) (bound_half _)
  have v : Selector.weight half f b ≤ 1 := mono_bound half avoid (all_valid _ _)
  linarith only [large n,v]

theorem mean (r : Realized (n+3) f) :
    (∑ x, ((reasons f x).card:ℝ)) ≤ (Fintype.card (Input I):ℝ)*(limit n:ℝ) := by
  have h := sum_le_sum (s := univ) (fun x _ => input_count f x)
  rw [sum_add_distrib] at h
  refine le_trans (h.trans (add_le_add (incidences _ _) (incidences _ _))) ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [one_cost r true,one_cost r false]) (Nat.cast_nonneg _)

theorem gap (m : ℕ) (lo : 2 ≤ m) :
    (2:ℝ)^m+1 ≤ (9/4:ℝ)^m := by
  induction m,lo using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ,pow_succ (9/4:ℝ)]
    linarith only [ih,pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]

theorem strict (n : ℕ) :
    (limit n:ℝ)+1 ≤ (3/2:ℝ)^(2^(n+2)) := by
  have t : 2 ≤ 2^(n+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ n+1 by omega)
  rw [show 2^(n+2) = 2*2^(n+1) from pow_succ' 2 (n+1),pow_mul]
  rw [show (3/2:ℝ)^2 = 9/4 by norm_num,limit,Nat.cast_pow,Nat.cast_ofNat]
  exact gap _ t

theorem small_input (r : Realized (n+3) f) : ∃ x, (reasons f x).card ≤ limit n := by
  by_contra! bigger
  have h : (∑ _ : Input I, (limit n:ℝ)) < ∑ x, ((reasons f x).card:ℝ) := by
    refine sum_lt_sum_of_nonempty univ_nonempty ?_
    intro x _
    exact_mod_cast bigger x
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact (not_lt.mpr (mean r)) h

end Direct.Primes.Depth.Point
