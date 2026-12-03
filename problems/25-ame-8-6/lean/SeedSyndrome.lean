import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Syndrome probability certificates for the seven-bit postselection argument. -/

open scoped BigOperators

namespace AME86.SeedSyndrome

def character (check syndrome : ℕ) : ℤ :=
  if (List.range 7).countP (fun i => check.testBit i && syndrome.testBit i) % 2 = 0
  then 1 else -1

/-- A nonnegative certificate majorizing the point indicator bounds the point
mass using only the zero Fourier moments in the supplied list. -/
theorem pointBound {d m : ℕ} (target : Fin d) (checks : Fin m → ℕ)
    (p : Fin d → ℝ) (a b : ℝ)
    (positive : ∀ s, 0 ≤ p s) (normalization : ∑ s, p s = 1)
    (moment : ∀ j, ∑ s, p s * (character (checks j) s.val : ℝ) = 0)
    (majorant : ∀ s, (if s = target then b else 0) ≤
      a + ∑ j, (character (checks j) s.val : ℝ)) :
    b * p target ≤ a := by
  calc
    b * p target = ∑ s, p s * (if s = target then b else 0) := by
      simp [mul_ite, mul_comm]
    _ ≤ ∑ s, p s * (a + ∑ j, (character (checks j) s.val : ℝ)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (majorant s) (positive s)
    _ = a := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, normalization, one_mul]
      have hz : (∑ s, p s * ∑ j, (character (checks j) s.val : ℝ)) = 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp [moment]
      rw [hz, add_zero]

/-- The three binary signs are indexed by the three Steane simplex generators. -/
def steaneWord (j : ℕ) : ℕ :=
  (if j.testBit 0 then 29 else 0) ^^^
  (if j.testBit 1 then 39 else 0) ^^^
  (if j.testBit 2 then 78 else 0)

theorem steaneWeightFour :
    (List.range 8 |>.map steaneWord).Nodup ∧
    ∀ j : Fin 7, (List.range 7).countP (steaneWord (j.val + 1)).testBit = 4 := by
  decide +kernel

private theorem steaneMajorant :
    ∀ s : Fin 8, (if s = 0 then (8 : ℤ) else 0) ≤
      1 + (List.ofFn fun j : Fin 7 => character (j.val + 1) s.val).sum := by
  decide +kernel

theorem steanePointBound (p : Fin 8 → ℝ)
    (positive : ∀ s, 0 ≤ p s) (normalization : ∑ s, p s = 1)
    (moment : ∀ j : Fin 7, ∑ s, p s * (character (j.val + 1) s.val : ℝ) = 0) :
    p 0 ≤ 1 / 8 := by
  have h := pointBound 0 (fun j : Fin 7 => j.val + 1) p 1 8 positive normalization moment
    (fun s => by
      have hz := steaneMajorant s
      rw [Fin.sum_ofFn] at hz
      split_ifs at hz ⊢ <;> exact_mod_cast hz)
  linarith

theorem steanePostselectionExcluded (p : Fin 8 → ℝ)
    (positive : ∀ s, 0 ≤ p s) (normalization : ∑ s, p s = 1)
    (moment : ∀ j : Fin 7, ∑ s, p s * (character (j.val + 1) s.val : ℝ) = 0)
    (postselection : 1 / 6 ≤ p 0) : False := by
  linarith [steanePointBound p positive normalization moment]

/-- Weight-four checks in the exceptional graph hyperplane. -/
def exceptionChecks : List ℕ :=
  [3, 5, 10, 12, 15, 18, 20, 23, 24, 33, 36, 40, 43, 65, 66, 80, 85, 96, 106, 116, 120]

private def exceptionCheck (j : Fin 21) : ℕ := exceptionChecks[j.val]!

private theorem exceptionMajorant :
    ∀ s : Fin 64, (if s = 0 then (24 : ℤ) else 0) ≤
      3 + (List.ofFn fun j : Fin 21 => character (exceptionCheck j) s.val).sum := by
  decide +kernel

theorem exceptionPointBound (p : Fin 64 → ℝ)
    (positive : ∀ s, 0 ≤ p s) (normalization : ∑ s, p s = 1)
    (moment : ∀ j : Fin 21, ∑ s, p s * (character (exceptionCheck j) s.val : ℝ) = 0) :
    p 0 ≤ 1 / 8 := by
  have h := pointBound 0 exceptionCheck p 3 24 positive normalization moment
    (fun s => by
      have hz := exceptionMajorant s
      rw [Fin.sum_ofFn] at hz
      split_ifs at hz ⊢ <;> exact_mod_cast hz)
  linarith

end AME86.SeedSyndrome

#print axioms AME86.SeedSyndrome.steaneWeightFour
#print axioms AME86.SeedSyndrome.steanePostselectionExcluded
#print axioms AME86.SeedSyndrome.exceptionPointBound
