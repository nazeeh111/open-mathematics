import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite inequality for the run counts in a tournament. The functions u and v
record starts with an ordinary predecessor and all ends, respectively.
The comparison for each exterior letter is a hypothesis of this general
inequality. The combinatorial record construction and analytic estimate
establish that comparison in the paper.
-/
namespace Adam.Dense
open Finset

variable {C Z : Type*} [Fintype C] [Fintype Z]

/-- Sum version of the second-moment bound. The coefficient d z absorbs
the constant in the gain estimate and the normalization by the part size. -/
theorem run_second_moment (k : C → ℝ) (u v : C → Z → ℝ) (d : Z → ℝ) (b : ℝ)
    (hk : ∀ c, 0 ≤ k c) (hu : ∀ c z, u c z = 0 ∨ u c z = 1)
    (hv : ∀ c z, 0 ≤ v c z) (hd : ∀ z, 0 ≤ d z)
    (starts : ∀ c, k c ≤ b + ∑ z, u c z)
    (ends : ∀ c, ∑ z, v c z = k c)
    (comparison : ∀ z, ∑ c, u c z ≤ d z * ∑ c, v c z) :
    ∑ c, k c ^ 2 ≤ (2 * b + ∑ z, d z) * ∑ c, k c := by
  let M := ∑ c, k c ^ 2
  have hm : 0 ≤ M := sum_nonneg fun c _ => sq_nonneg _
  have h₁ (z : Z) : (∑ c, k c * u c z) ^ 2 ≤ (M * d z) * ∑ c, v c z := by
    have hsq (c : C) : u c z ^ 2 = u c z := by
      rcases hu c z with h | h <;> simp [h]
    have h := sum_mul_sq_le_sq_mul_sq univ k (fun c => u c z)
    simp only [hsq] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (comparison z) hm)
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun z => ∑ c, k c * u c z)
    (f := fun z => M * d z) (g := fun z => ∑ c, v c z)
    (fun z _ => mul_nonneg hm (hd z))
    (fun z _ => sum_nonneg fun c _ => hv c z)
    (fun z _ => h₁ z)
  have he : (∑ z, ∑ c, v c z) = ∑ c, k c := by
    rw [sum_comm]
    simp_rw [ends]
  rw [← mul_sum, he, mul_assoc] at h₂
  have h₃ := two_mul_le_add_of_sq_le_mul hm
    (mul_nonneg (sum_nonneg fun z _ => hd z) (sum_nonneg fun c _ => hk c)) h₂
  have h₄ : M ≤ b * (∑ c, k c) + ∑ z, ∑ c, k c * u c z := by
    unfold M
    rw [sum_comm (s := (univ : Finset Z)) (t := (univ : Finset C)),
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_sum, mul_comm b, ← mul_add, sq]
    exact mul_le_mul_of_nonneg_left (starts c) (hk c)
  change M ≤ _
  linarith only [h₃, h₄]

/-- Conversion to the first moment with no division or nonemptiness condition. -/
theorem run_first_moment (k : C → ℝ) (D : ℝ) (hk : ∀ c, 0 ≤ k c) (hd : 0 ≤ D)
    (second : ∑ c, k c ^ 2 ≤ D * ∑ c, k c) :
    ∑ c, k c ≤ D * (Fintype.card C : ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq univ k (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ] at h
  rcases (sum_nonneg (s := univ) (fun c _ => hk c)).eq_or_lt with e | p
  · rw [← e]
    exact mul_nonneg hd (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ p
  rw [← sq]
  exact h.trans ((mul_le_mul_of_nonneg_right second (Nat.cast_nonneg _)).trans_eq
    (by ring))

end Adam.Dense
