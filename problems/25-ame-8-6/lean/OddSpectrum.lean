import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Spectral inequalities for a two-term superposition on an odd-dimensional cut. -/

open scoped BigOperators

namespace AME86.OddSpectrum

/-- The odd number of sine signs forces a nonzero total squared cosine. -/
theorem cosineSquaresLower (d : ℕ) (odd : d % 2 = 1) (s c : Fin d → ℝ)
    (unit : ∀ i, s i ^ 2 + c i ^ 2 = 1) (zeroSin : ∑ i, s i = 0) :
    1 ≤ ∑ i, c i ^ 2 := by
  classical
  let bit (i : Fin d) : ℤ := if 0 ≤ s i then 1 else 0
  let sign (i : Fin d) : ℤ := 2 * bit i - 1
  have parity : (∑ i, sign i) = 2 * (∑ i, bit i) - (d : ℤ) := by
    simp [sign, Finset.sum_sub_distrib, Finset.mul_sum]
  have hn : (∑ i, sign i) ≠ 0 := by
    omega
  have hlower : (1 : ℝ) ≤ |∑ i, (sign i : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have htriangle := Finset.abs_sum_le_sum_abs (fun i => (sign i : ℝ) - s i)
    (Finset.univ : Finset (Fin d))
  rw [Finset.sum_sub_distrib, zeroSin, sub_zero] at htriangle
  refine hlower.trans (htriangle.trans (Finset.sum_le_sum fun i _ => ?_))
  have hunit := unit i
  have habs : |s i| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c i)]) (by norm_num)
  have hsbound := abs_le.mp habs
  by_cases hi : 0 ≤ s i
  · have hs : (sign i : ℝ) = 1 := by simp [sign, bit, hi]
    rw [hs, abs_of_nonneg (sub_nonneg.mpr hsbound.2)]
    nlinarith [mul_nonneg hi (sub_nonneg.mpr hsbound.2)]
  · have hs : (sign i : ℝ) = -1 := by simp [sign, bit, hi]
    rw [hs, abs_of_nonpos (by linarith [hsbound.1])]
    nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hi)) (by linarith [hsbound.1] : 0 ≤ 1 + s i)]

private theorem squareSum (d : ℕ) (c : Fin d → ℝ) (r : ℝ)
    (zeroCos : ∑ i, c i = 0) :
    (∑ i, (1 + r * c i) ^ 2) = (d : ℝ) + r ^ 2 * ∑ i, c i ^ 2 := by
  calc
    _ = ∑ i : Fin d, (1 + (2 * r) * c i + r ^ 2 * c i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, zeroCos]

/-- Purity of the candidate spectrum is at least the uniform purity plus
the square of the cosine coefficient divided by the square of the dimension. -/
theorem purityGap (d : ℕ) (odd : d % 2 = 1) (s c : Fin d → ℝ) (r : ℝ)
    (unit : ∀ i, s i ^ 2 + c i ^ 2 = 1)
    (zeroSin : ∑ i, s i = 0) (zeroCos : ∑ i, c i = 0) :
    1 / (d : ℝ) + r ^ 2 / (d : ℝ) ^ 2 ≤
      ∑ i, ((1 + r * c i) / (d : ℝ)) ^ 2 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hc := cosineSquaresLower d odd s c unit zeroSin
  have hmul := mul_le_mul_of_nonneg_left hc (sq_nonneg r)
  calc
    _ = ((d : ℝ) + r ^ 2) / (d : ℝ) ^ 2 := by field_simp; ring
    _ ≤ ((d : ℝ) + r ^ 2 * ∑ i, c i ^ 2) / (d : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg (d : ℝ))
    _ = _ := by
      simp only [div_pow]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, squareSum d c r zeroCos]

theorem twoWeightPurityGap (d : ℕ) (odd : d % 2 = 1) (s c : Fin d → ℝ) (p : ℝ)
    (probability : 0 ≤ p * (1 - p)) (unit : ∀ i, s i ^ 2 + c i ^ 2 = 1)
    (zeroSin : ∑ i, s i = 0) (zeroCos : ∑ i, c i = 0) :
    1 / (d : ℝ) + 4 * p * (1 - p) / (d : ℝ) ^ 2 ≤
      ∑ i, ((1 + 2 * Real.sqrt (p * (1 - p)) * c i) / (d : ℝ)) ^ 2 := by
  have h := purityGap d odd s c (2 * Real.sqrt (p * (1 - p))) unit zeroSin zeroCos
  rw [mul_pow, Real.sq_sqrt probability] at h
  convert h using 2; ring

/-- Each normalized spectral value is at most `(1 + r) / d`. -/
theorem eigenvalueUpper (d : ℕ) (s c : Fin d → ℝ) (r : ℝ)
    (nonnegative : 0 ≤ r) (unit : ∀ i, s i ^ 2 + c i ^ 2 = 1) (i : Fin d) :
    (1 + r * c i) / (d : ℝ) ≤ (1 + r) / (d : ℝ) := by
  have hunit := unit i
  have habs : |c i| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (s i)]) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left ((le_abs_self (c i)).trans habs) nonnegative
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)

end AME86.OddSpectrum

#print axioms AME86.OddSpectrum.cosineSquaresLower
#print axioms AME86.OddSpectrum.twoWeightPurityGap
#print axioms AME86.OddSpectrum.eigenvalueUpper
