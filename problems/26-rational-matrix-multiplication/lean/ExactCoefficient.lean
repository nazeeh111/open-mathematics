import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RationalMatrixMultiplication

abbrev Index := Fin 4 × Fin 4
abbrev Entries := Index → ℚ

variable {r : ℕ}

/-- The coefficient of `A x * B y` in the output entry `z` of a rank scheme. -/
def coefficient (U V W : Fin r → Entries) (x y z : Index) : ℚ :=
  ∑ t, (U t x * V t y) * W t z

/-- Evaluate the rank scheme over rational matrix entries. -/
def evaluate (U V W : Fin r → Entries) (A B : Entries) (z : Index) : ℚ :=
  ∑ t, ((∑ x, U t x * A x) * (∑ y, V t y * B y)) * W t z

/-- The structure constants for ordinary matrix multiplication. -/
def target (x y z : Index) : ℚ :=
  ∑ k : Fin 4, if x = (z.1, k) ∧ y = (k, z.2) then 1 else 0

/-- Checking all entries of the coefficient tensor suffices for all rational inputs. -/
theorem evaluate_eq_mul_of_coefficients (U V W : Fin r → Entries)
    (h : ∀ x y z, coefficient U V W x y z = target x y z)
    (A B : Entries) (z : Index) :
    evaluate U V W A B z = ∑ k : Fin 4, A (z.1, k) * B (k, z.2) := by
  calc
    evaluate U V W A B z =
        ∑ t : Fin r, ∑ x : Index, ∑ y : Index,
          ((U t x * A x) * (V t y * B y)) * W t z := by
      unfold evaluate
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ t : Fin r, ∑ x : Index, ∑ y : Index,
          (U t x * V t y * W t z) * (A x * B y) := by
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ∑ x : Index, ∑ y : Index, coefficient U V W x y z * (A x * B y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      simp only [coefficient, Finset.sum_mul]
    _ = ∑ k : Fin 4, ∑ x : Index, ∑ y : Index,
          (if x = (z.1, k) ∧ y = (k, z.2) then 1 else 0) * (A x * B y) := by
      simp only [h, target, Finset.sum_mul]
      calc
        _ = ∑ x : Index, ∑ k : Fin 4, ∑ y : Index,
            (if x = (z.1, k) ∧ y = (k, z.2) then 1 else 0) * (A x * B y) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ k : Fin 4, A (z.1, k) * B (k, z.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = ∑ x : Index, if x = (z.1, k) then A x * B (k, z.2) else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hleft : x = (z.1, k)
          · simp [hleft, ite_mul]
          · simp [hleft]
        _ = _ := by simp

#print axioms evaluate_eq_mul_of_coefficients

end RationalMatrixMultiplication
