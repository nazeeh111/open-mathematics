import CutForm
import Mathlib.Data.Real.Basic

/-!
# Comparing two systems of cuts

The vectors in U represent cuts for the deleted symbols. X and Y are the
matched cuts on a common partition of the threshold interval. An interval
of length h is represented by a column multiplied by the square root of h.
Only their finite linear algebra is used here.
-/

namespace Balance.Comparison
open Finset

variable {I A B C : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]

def ip (a b : I → ℝ) := ∑ i, a i * b i

def gram (U : A → I → ℝ) (i j : I) := ∑ h, U h i * U h j

def dot (D E : I → I → ℝ) := ∑ i, ∑ j, D i j * E i j

def frobSq (D : I → I → ℝ) := dot D D

def cost (U : A → I → ℝ) (X : B → I → ℝ) :=
  ∑ h, ∑ k, ip (U h) (X k) ^ 2

theorem gram_dot (U : A → I → ℝ) (X : B → I → ℝ) :
    dot (gram U) (gram X) = cost U X := by
  unfold dot gram cost ip
  simp_rw [Finset.sum_mul_sum, sq, Finset.sum_mul_sum]
  calc
    _ = ∑ h, ∑ i, ∑ j, ∑ k, U h i * U h j * (X k i * X k j) := by
      rw [sum_comm (f := fun h i => ∑ j, ∑ k, U h i * U h j * (X k i * X k j))]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro h _
      rw [sum_comm (f := fun k i => ∑ j, U h i * X k i * (U h j * X k j))]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      exact sum_congr rfl (fun j _ => by ring)

theorem diagonal_part (U : A × B → I → ℝ) :
    ∑ h : A, frobSq (gram (fun k : B => U (h,k))) ≤ frobSq (gram U) := by
  classical
  simp only [frobSq, gram_dot, cost, Fintype.sum_prod_type]
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro k _
  exact single_le_sum (f := fun j => ∑ l, ip (U (h,k)) (U (j,l)) ^ 2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ h)

lemma scalar (x y t : ℝ) (ht : 0 < t) :
    t * ((1 - t) * y^2 - x^2) ≤ (x - y)^2 := by
  nlinarith [sq_nonneg (x - y + t * y), mul_nonneg ht.le (sq_nonneg (x - y))]

theorem energy_shift (U : A → I → ℝ) (X Y : B → I → ℝ) (t : ℝ) (ht : 0 < t) :
    t * ((1 - t) * cost U Y - cost U X) ≤ cost U (fun k i => X k i - Y k i) := by
  simp only [cost, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro k _
  simp only [ip, mul_sub, sum_sub_distrib]
  rw [← mul_sub]
  exact scalar _ _ _ ht

lemma add_bilinear (D E F : I → I → ℝ) :
    dot D (fun i j => E i j + F i j) = dot D E + dot D F := by
  simp only [dot, mul_add, sum_add_distrib]

lemma sub_bilinear (D E F : I → I → ℝ) :
    dot D (fun i j => E i j - F i j) = dot D E - dot D F := by
  simp only [dot, mul_sub, sum_sub_distrib]

lemma scale_bilinear (a : ℝ) (D E : I → I → ℝ) :
    dot D (fun i j => a * E i j) = a * dot D E := by
  simp only [dot, mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl (fun j _ => by ring)

lemma dual (D E : I → I → ℝ) :
    2 * dot D E ≤ frobSq D + frobSq E := by
  simp only [frobSq, dot, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  nlinarith [sq_nonneg (D i j - E i j)]

/-- Finite comparison with an arbitrary reference matrix H.
For centered cut vectors H is the projection off the constants.
The discrepancy E is the difference of the two errors after scaling. -/
theorem transport (U : A → I → ℝ) (X Y : B → I → ℝ)
    (E H : I → I → ℝ) (a t : ℝ) (ht : 0 < t)
    (h : ∀ i j, gram U i j + gram X i j - (1-t) * gram Y i j = a * H i j + E i j) :
    t * frobSq (gram U) ≤
      t * frobSq E + 2*t*a*dot (gram U) H + 2*cost U (fun k i => X k i - Y k i) := by
  have eq : (fun i j => gram U i j + gram X i j - (1-t) * gram Y i j) =
      (fun i j => a * H i j + E i j) := funext fun i => funext fun j => h i j
  have hz := congrArg (dot (gram U)) eq
  rw [sub_bilinear, add_bilinear, scale_bilinear, add_bilinear, scale_bilinear,
    gram_dot U X, gram_dot U Y] at hz
  have d := dual (gram U) E
  have s := energy_shift U X Y t ht
  unfold frobSq at *
  linarith only [s, congrArg (t * ·) hz, mul_le_mul_of_nonneg_left d ht.le]

end Balance.Comparison
