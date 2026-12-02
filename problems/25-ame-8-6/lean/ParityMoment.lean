import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A moment obstruction to even Hamming weight at Bernoulli biases 1/3 and 1/6. -/

open scoped BigOperators

namespace AME86.ParityMoment

def evenTest (x : ℝ) : ℝ := x * (x - 2) * (x - 4) * (x - 6)

theorem evenTest_expand (x : ℝ) :
    evenTest x =
      x * (x - 1) * (x - 2) * (x - 3) -
      6 * (x * (x - 1) * (x - 2)) + 15 * (x * (x - 1)) - 15 * x := by
  unfold evenTest
  ring

/-- The polynomial is nonnegative on the five even totals from zero to eight. -/
theorem evenTest_nonneg (k : Fin 5) : 0 ≤ evenTest (2 * (k.val : ℝ)) := by
  fin_cases k <;> norm_num [evenTest]

private theorem expectedTest {n : ℕ} (mass x : Fin n → ℝ) (p : ℝ)
    (m1 : ∑ k, mass k * x k = 8 * p)
    (m2 : ∑ k, mass k * (x k * (x k - 1)) = 56 * p^2)
    (m3 : ∑ k, mass k * (x k * (x k - 1) * (x k - 2)) = 336 * p^3)
    (m4 : ∑ k, mass k * (x k * (x k - 1) * (x k - 2) * (x k - 3)) = 1680 * p^4) :
    ∑ k, mass k * evenTest (x k) =
      1680 * p^4 - 6 * (336 * p^3) + 15 * (56 * p^2) - 15 * (8 * p) := by
  calc
    _ = ∑ k, (mass k * (x k * (x k - 1) * (x k - 2) * (x k - 3)) -
        6 * (mass k * (x k * (x k - 1) * (x k - 2))) +
        15 * (mass k * (x k * (x k - 1))) - 15 * (mass k * x k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [evenTest_expand]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, m1, m2, m3, m4]

/-- A nonnegative mass on totals 0, 2, 4, 6 and 8 cannot have the factorial
moments of eight four-wise independent Bernoulli variables at either bias. -/
theorem noEvenTotal (mass : Fin 5 → ℝ) (p : ℝ)
    (bias : p = 1 / 3 ∨ p = 1 / 6)
    (nonnegative : ∀ k, 0 ≤ mass k)
    (m1 : ∑ k, mass k * (2 * (k.val : ℝ)) = 8 * p)
    (m2 : ∑ k, mass k * ((2 * (k.val : ℝ)) * (2 * (k.val : ℝ) - 1)) = 56 * p^2)
    (m3 : ∑ k, mass k * ((2 * (k.val : ℝ)) * (2 * (k.val : ℝ) - 1) *
      (2 * (k.val : ℝ) - 2)) = 336 * p^3)
    (m4 : ∑ k, mass k * ((2 * (k.val : ℝ)) * (2 * (k.val : ℝ) - 1) *
      (2 * (k.val : ℝ) - 2) * (2 * (k.val : ℝ) - 3)) = 1680 * p^4) : False := by
  have h : 0 ≤ ∑ k, mass k * evenTest (2 * (k.val : ℝ)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (nonnegative k) (evenTest_nonneg k)
  rw [expectedTest mass (fun k => 2 * (k.val : ℝ)) p m1 m2 m3 m4] at h
  rcases bias with hp | hp <;> rw [hp] at h <;> norm_num at h

end AME86.ParityMoment

#print axioms AME86.ParityMoment.noEvenTotal
