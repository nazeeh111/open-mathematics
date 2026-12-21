import Direct.FanLens

/-! Central coefficients after taking differences at the two complex endpoints. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 2000000

theorem center_step (n : ℕ) :
    2 * (2*n).choose n ≤ (2*(n+1)).choose (n+1) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.choose_succ_succ,
    Nat.choose_succ_succ]
  have h : (2*n).choose n ≤ (2*n+1).choose n := Nat.choose_le_choose n (by omega)
  omega

theorem center_min (n : ℕ) : 2^n ≤ (2*n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans (center_step n)

theorem center_extra (n : ℕ) : 3 * 2^(n+1) ≤ (2*(n+2)).choose (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := center_step (n+2)
    refine le_trans ?_ h
    change 3 * 2^(n+1+1) ≤ _
    rw [pow_succ _ (n+1)]
    omega

theorem middle (n : ℕ) :
    (2:ℝ)^n ≤ ((2*n).choose n : ℝ)^2 * (3/4 : ℝ)^(2*n) := by
  have e : (2:ℝ)^n ≤ ((2*n).choose n : ℝ) := by exact_mod_cast center_min n
  calc
    (2:ℝ)^n ≤ ((2:ℝ)^2 * (3/4 : ℝ)^2)^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2:ℝ)^n)^2 * (3/4 : ℝ)^(2*n) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 2 n]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) e 2) (by positivity)

theorem middle_extra {n : ℕ} (big : 2 ≤ n) :
    (2:ℝ)^n ≤ ((2*n).choose n : ℝ)^2 * (3/4 : ℝ)^(2*n+1) := by
  have ext : 3 * 2^n ≤ 2 * (2*n).choose n := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le big
    rw [Nat.add_comm 2 p]
    have h := center_extra p
    rw [pow_succ _ (p+1)]
    omega
  have e : 3 * (2:ℝ)^n ≤ 2 * ((2*n).choose n : ℝ) := by exact_mod_cast ext
  have u : (3/2 : ℝ) * 2^n ≤ ((2*n).choose n : ℝ) := by linarith
  calc
    (2:ℝ)^n ≤ ((2:ℝ)^2 * (3/4 : ℝ)^2)^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2:ℝ)^n)^2 * (3/4 : ℝ)^(2*n) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 2 n]
    _ ≤ ((3/2:ℝ) * 2^n)^2 * (3/4:ℝ)^(2*n+1) := by
      rw [mul_pow,pow_succ _ (2*n)]
      nlinarith [show 0 ≤ ((2:ℝ)^n)^2 * (3/4:ℝ)^(2*n) from by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) u 2) (by positivity)

end Direct.Fan
