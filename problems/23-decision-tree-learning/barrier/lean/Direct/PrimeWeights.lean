import Direct.PrimeCount
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! Prices for the two values of an input bit. The denominator of
the initial price is at least sixteen, including at ranks zero and one. -/

open Finset
noncomputable section
namespace Direct.Primes.Price

def den (k : ℕ) := max 16 (6*k+1)
def p (k : ℕ) : ℝ := 8 / den k

variable {i j r v d : ℕ}

theorem den_pos (i : ℕ) : 0 < (den i : ℝ) := by
  have h : 0 < den i := by unfold den; omega
  exact_mod_cast h

theorem pos (i : ℕ) : 0 < p i := div_pos (by norm_num) (den_pos _)

theorem compare (h : den i ≤ v*den j) : p j ≤ (v:ℝ) * p i := by
  rw [p,p,← mul_div_assoc]
  apply (div_le_div_iff₀ (den_pos _) (den_pos _)).mpr
  have g : (den i : ℝ) ≤ v*(den j : ℝ) := by exact_mod_cast h
  linarith only [g]

theorem half (h : i ≤ 2) : p i = 1/2 := by
  rw [p,show den i = 16 by unfold den; omega]
  norm_num

theorem falling (h : i ≤ j) : p j ≤ p i := by
  simpa using compare (i := i) (j := j) (v := 1) (by unfold den; omega)

theorem le_half (i : ℕ) : p i ≤ 1/2 := (falling (Nat.zero_le i)).trans_eq (half (by decide))

theorem shift (h : j ≤ i+2) : p i ≤ 2*p j := by
  simpa using compare (i := j) (j := i) (v := 2) (by unfold den; omega)

theorem pay_one (h : 1 ≤ v) : p (r+1) ≤ (v:ℝ)*p (r+v) := by
  apply compare
  have u : den (r+1) ≥ 6*(r+1)+1 := by unfold den; omega
  have b := Nat.mul_le_mul_left (v-1) (show 6 ≤ den (r+1) by unfold den; omega)
  have c := congrArg (· * den (r+1)) (Nat.sub_add_cancel h)
  have h' : den (r+1) ≤ v*den (r+1) := by simpa only [one_mul] using Nat.mul_le_mul_right (den (r+1)) h
  have e : 6*(r+v)+1 ≤ v*den (r+1) := by
    nlinarith only [b,c,u,Nat.sub_add_cancel h]
  unfold den at h' e ⊢
  omega

theorem pay_two (h : 2 ≤ v) : p (r-1) ≤ (v:ℝ)*p (r+v) := by
  apply compare
  have u : 6*(r+2)+1 ≤ 2*den (r-1) := by unfold den; omega
  have b := Nat.mul_le_mul_left (v-2) (show 6 ≤ den (r-1) by unfold den; omega)
  have c := congrArg (· * den (r-1)) (Nat.sub_add_cancel h)
  have h' : 2*den (r-1) ≤ v*den (r-1) := Nat.mul_le_mul_right _ h
  have e : 6*(r+v)+1 ≤ v*den (r-1) := by
    nlinarith only [b,c,u,Nat.sub_add_cancel h]
  unfold den at h' e ⊢
  omega

theorem full (h : 2 ≤ d) : 1 ≤ (d:ℝ)*p d := by
  rw [p,← mul_div_assoc,le_div_iff₀ (den_pos _),one_mul]
  have cap : den d ≤ d*8 := by unfold den; omega
  exact_mod_cast cap

theorem limit (i : ℕ) : (i:ℝ)*p i ≤ 4/3 := by
  rw [p,← mul_div_assoc]
  apply (div_le_div_iff₀ (den_pos i) (by norm_num : (0:ℝ)<3)).mpr
  have cap : 6*i ≤ den i := by unfold den; omega
  have g : (6:ℝ)*i ≤ den i := by exact_mod_cast cap
  linarith only [g]

theorem ratios (h : 3 ≤ r) (v : ℕ) :
    p (3+v)*p r ≤ p (r+v)*p 3 := by
  have g : den (r+v)*den 3 ≤ den (3+v)*den r := by
    rw [show den (r+v) = 6*(r+v)+1 by unfold den; omega,
      show den 3 = 19 by decide,show den (3+v) = 6*(3+v)+1 by unfold den; omega,
      show den r = 6*r+1 by unfold den; omega]
    linarith only [Nat.mul_le_mul_right v h]
  unfold p
  rw [div_mul_div_comm,div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (den_pos _) (den_pos _))
    (mul_pos (den_pos _) (den_pos _))).mpr
  have t : (den (r+v):ℝ)*den 3 ≤ (den (3+v):ℝ)*den r := by exact_mod_cast g
  linarith only [t]

theorem short (r : ℕ) : p r ≤ p (r+2)+p (r+5) := by
  by_cases h : 3 ≤ r
  · have m : p 3 ≤ p (3+2)+p (3+5) := by norm_num [p,den]
    apply le_of_mul_le_mul_right _ (pos 3)
    linarith only [mul_le_mul_of_nonneg_right m (pos r).le,ratios h 2,ratios h 5]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl|rfl|rfl <;> norm_num [p,den]

theorem long (r : ℕ) : p r ≤ p (r+4)+p (r+6)+p (r+8) := by
  by_cases h : 3 ≤ r
  · have m : p 3 ≤ p (3+4)+p (3+6)+p (3+8) := by norm_num [p,den]
    apply le_of_mul_le_mul_right _ (pos 3)
    linarith only [mul_le_mul_of_nonneg_right m (pos r).le,ratios h 4,ratios h 6,ratios h 8]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl|rfl|rfl <;> norm_num [p,den]

end Direct.Primes.Price
