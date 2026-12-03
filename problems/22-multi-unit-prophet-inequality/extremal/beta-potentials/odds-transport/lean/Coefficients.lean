import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators
open Finset

namespace Prophet58.OddsTransport

/-- Degree is k+e. The unsigned convolution combines the derivative's
binomial-tail coefficient with the negative-binomial expansion. -/
def coefficientSum (k e m : ℕ) : ℕ :=
  ∑ j ∈ range m, (k + j).choose k * (k + j + e).choose e

private theorem coefficient_term (k e j : ℕ) :
    (k + j).choose k * (k + j + e).choose e =
      (k + e).choose k * (k + e + j).choose (k + e) := by
  have h := Nat.choose_mul (n := k + e + j) (k := k + e) (s := e)
    (by omega) (by omega)
  rw [show k + e + j - e = k + j by omega,
      show k + e - e = k by omega] at h
  rw [show k + j + e = k + e + j by omega]
  simpa [Nat.choose_symm_add (a := k) (b := e), Nat.mul_comm] using h.symm

/-- Hockey-stick simplification of the Taylor coefficient sum. -/
theorem coefficient_sum (k e m : ℕ) :
    coefficientSum k e m = (k + e).choose k * (m + (k + e)).choose (k + e + 1) := by
  cases m with
  | zero => simp [coefficientSum]
  | succ m =>
    unfold coefficientSum
    calc
      _ = (k + e).choose k * (∑ j ∈ range (m + 1), (j + (k + e)).choose (k + e)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.add_comm j (k + e)]
        exact coefficient_term k e j
      _ = _ := by rw [Nat.sum_range_add_choose]; congr 2; omega

/-- Cross-multiplied adjacent coefficient ratio. After division by the
horizon-specific m factors its normalized ratio is (m+1)/(m+d+1). -/
theorem coefficient_ratio (k e m : ℕ) (hm : 0 < m) :
    m * coefficientSum k e (m + 1) = (m + (k + e) + 1) * coefficientSum k e m := by
  rw [coefficient_sum, coefficient_sum]
  have h := Nat.choose_mul_succ_eq (m + (k + e)) (k + e + 1)
  rw [show m + (k + e) + 1 - (k + e + 1) = m by omega] at h
  rw [show m + 1 + (k + e) = m + (k + e) + 1 by omega]
  calc
    _ = (k + e).choose k * ((m + (k + e) + 1).choose (k + e + 1) * m) := by ac_rfl
    _ = _ := by rw [← h]; ac_rfl

#print axioms coefficient_sum
#print axioms coefficient_ratio

end Prophet58.OddsTransport
