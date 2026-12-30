import Direct.PolyPile
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
## A finite estimate for the extrapolation sum

Write K for the number of piles and d for the degree. A selector monomial
of order r contributes a factor 2^r from its alternating difference.
Multiplying the truncated binomial sum by d! bounds it by (2K+d)^d.
The elementary estimate d^d ≤ (11/4)^d d! then suffices for the constant
12. All sums here are finite, including the estimate for reciprocal factorials.
-/

open Finset
namespace Direct.PolyPile

/-- Number of pairs (Q,Z) with Z ⊆ Q and |Q| ≤ d among K selectors. -/
def volume (K d : ℕ) : ℕ := ∑ r ∈ range (d+1), K.choose r * 2^r

/-- Each new top layer costs at most (2K)^d after multiplying by d!. -/
theorem factorial_volume (K d : ℕ) : d.factorial * volume K d ≤ (2*K+d)^d := by
  induction d with
  | zero => simp [volume]
  | succ d ih =>
    have prev := ih.trans (Nat.pow_le_pow_left (show 2*K+d ≤ 2*K+d.succ by omega) d)
    have top : d.succ.factorial * (K.choose d.succ * 2^d.succ) ≤ (2*K)^d.succ := by
      rw [← Nat.mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,mul_pow,
        Nat.mul_comm _ (K ^ d.succ)]
      exact Nat.mul_le_mul_right _ (K.descFactorial_le_pow _)
    have next : (2*K)^d.succ ≤ (2*K) * (2*K+d.succ)^d := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) d)
    calc
      _ = d.succ * (d.factorial * volume K d) +
          d.succ.factorial * (K.choose d.succ * 2^d.succ) := by
        rw [volume,sum_range_succ,mul_add,volume,Nat.factorial_succ,mul_assoc]
      _ ≤ d.succ * (2*K+d.succ)^d + (2*K) * (2*K+d.succ)^d :=
        Nat.add_le_add (Nat.mul_le_mul_left _ prev) (top.trans next)
      _ = _ := by rw [← add_mul,add_comm d.succ,← pow_succ']

/-- Starting at 2!, each next reciprocal is at most one third as large.
The unused allowance of half the last term closes the induction. -/
private theorem partial_tail (n : ℕ) :
    (∑ k ∈ range (n+3), 1 / (k.factorial : ℝ)) +
    (1/2) * (1 / ((n+2).factorial : ℝ)) ≤ 11/4 := by
  induction n with
  | zero => norm_num [sum_range_succ,Nat.factorial]
  | succ n ih =>
    have pos : (0 : ℝ) < ((n+3 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n+2)
    have step : (3 : ℝ) * (1 / ((n+3).factorial : ℝ)) ≤
        1 / ((n+2).factorial : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((n+3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
      refine (mul_le_mul_of_nonneg_right h3
        (one_div_nonneg.mpr (Nat.cast_nonneg (n+3).factorial))).trans_eq ?_
      rw [Nat.factorial_succ (n+2),Nat.cast_mul,← mul_div_assoc,
        mul_div_mul_left _ _ pos.ne']
    rw [sum_range_succ]
    change (∑ k ∈ range (n+3), 1 / (k.factorial : ℝ)) +
      1 / ((n+3).factorial : ℝ) + (1/2) * (1 / ((n+3).factorial : ℝ)) ≤ 11/4
    linarith only [ih,step]

private theorem partial_sum (n : ℕ) :
    ∑ k ∈ range (n+1), 1 / (k.factorial : ℝ) ≤ 11/4 := by
  match n with
  | 0 => norm_num [sum_range_succ,Nat.factorial]
  | 1 => norm_num [sum_range_succ,Nat.factorial]
  | m+2 =>
    have h : (0 : ℝ) ≤ (1/2) * (1 / ((m+2).factorial : ℝ)) :=
      mul_nonneg (by norm_num) (one_div_nonneg.mpr (Nat.cast_nonneg _))
    exact (le_add_of_nonneg_right h).trans (partial_tail m)

/-- The binomial theorem needs no division by n, so n=0 is allowed. -/
private theorem power_step (n : ℕ) : ((n:ℝ)+1)^n ≤ (n:ℝ)^n * (11/4) := by
  rw [add_comm,add_pow]
  calc
    _ ≤ ∑ k ∈ range (n+1), (n:ℝ)^n * (1 / (k.factorial : ℝ)) := by
      refine sum_le_sum ?_
      intro k hk
      have kn := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [one_pow,one_mul]
      refine (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div (α := ℝ) k n)
        (pow_nonneg (Nat.cast_nonneg n) (n-k))).trans_eq ?_
      rw [← mul_div_assoc,← pow_add,Nat.sub_add_cancel kn,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (partial_sum n) (pow_nonneg (Nat.cast_nonneg n) n)

/-- A factorial lower bound with an explicit rational constant. -/
theorem factorial_bound (n : ℕ) :
    (n:ℝ)^n ≤ (11/4:ℝ)^n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ (11/4:ℝ),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have pos : 0 ≤ (n:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    refine (mul_le_mul_of_nonneg_right (power_step n) pos).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 11/4)) pos).trans_eq ?_
    ring

/-- The truncated binomial sum is at most (12M)^d for the pile count above. -/
theorem volume_bound {K d : ℕ} {M : ℝ} (hM : 10 ≤ M)
    (count : (K:ℝ) ≤ 21 / 10 * d * M) :
    (volume K d : ℝ) ≤ (12*M)^d := by
  have pos : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have cost : (d.factorial : ℝ) * volume K d ≤ (2*(K:ℝ)+d)^d := by
    exact_mod_cast factorial_volume K d
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have step : 2*(K:ℝ)+d ≤ d * (48/11*M) := by
    have hm := mul_le_mul_of_nonneg_left hM d0
    linarith
  apply le_of_mul_le_mul_left _ pos
  refine cost.trans ((pow_le_pow_left₀ (by linarith) step d).trans ?_)
  rw [mul_pow]
  have base : 0 ≤ 48/11*M := by linarith
  refine (mul_le_mul_of_nonneg_right (factorial_bound d) (pow_nonneg base d)).trans_eq ?_
  rw [mul_comm _ (d.factorial : ℝ),mul_assoc,← mul_pow]
  congr 2
  ring

end Direct.PolyPile
