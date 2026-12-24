import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trace inequalities used for fourth moments of symmetric matrices. -/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S]

lemma trace_norm_nonneg (X : Matrix S S ℝ) : 0 ≤ trace (X * Xᵀ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

variable [DecidableEq S]

/-- Comparing a matrix with its transpose in the Frobenius norm. -/
lemma trace_sq_le (X : Matrix S S ℝ) : trace (X ^ 2) ≤ trace (X * Xᵀ) := by
  have h := trace_norm_nonneg (X - Xᵀ)
  rw [transpose_sub, transpose_transpose, sub_mul, mul_sub, mul_sub,
    trace_sub, trace_sub, trace_sub, trace_transpose_mul, trace_mul_comm Xᵀ X] at h
  rw [pow_two]
  linarith

lemma trace_sq_mul_le {X Y : Matrix S S ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    trace ((X * Y) ^ 2) ≤ trace (X ^ 2 * Y ^ 2) := by
  refine (trace_sq_le _).trans_eq ?_
  rw [transpose_mul, hX, hY, ← Matrix.mul_assoc, trace_mul_cycle,
    pow_two, pow_two, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma trace_sandwich_sq (X Y : Matrix S S ℝ) :
    trace ((Y * X * Y) ^ 2) = trace ((X * Y ^ 2) ^ 2) := by
  simp only [pow_two, Matrix.mul_assoc]
  rw [trace_mul_comm Y]
  simp only [Matrix.mul_assoc]

private lemma trace_product_le {A B : Matrix S S ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    2 * trace (A * B) ≤ trace (A ^ 2) + trace (B ^ 2) := by
  have h := trace_norm_nonneg (A - B)
  rw [transpose_sub, hA, hB, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub,
    trace_sub, trace_mul_comm B A] at h
  rw [pow_two, pow_two]
  linarith

/-- Fourth-power trace estimate by three applications of the Frobenius inequality. -/
lemma trace_four_mul_le {X Y : Matrix S S ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    trace ((X * Y) ^ 4) ≤ trace (X ^ 4 * Y ^ 4) := by
  let A := Y * X ^ 2 * Y
  let B := X * Y ^ 2 * X
  have hA : Aᵀ = A := by simp [A, transpose_pow, hX, hY, Matrix.mul_assoc]
  have hB : Bᵀ = B := by simp [B, transpose_pow, hX, hY, Matrix.mul_assoc]
  have hAB := trace_product_le hA hB
  have ha : trace (A ^ 2) = trace ((X ^ 2 * Y ^ 2) ^ 2) :=
    trace_sandwich_sq (X ^ 2) Y
  have hb : trace (B ^ 2) = trace ((X ^ 2 * Y ^ 2) ^ 2) := by
    rw [show B = X * Y ^ 2 * X from rfl, trace_sandwich_sq, pow_two (Y ^ 2 * X ^ 2),
      pow_two (X ^ 2 * Y ^ 2), Matrix.mul_assoc, trace_mul_comm (Y ^ 2)]
    simp only [Matrix.mul_assoc]
  rw [ha, hb] at hAB
  calc
    _ = trace (((X * Y) ^ 2) ^ 2) := by rw [← pow_mul]
    _ ≤ trace ((X * Y) ^ 2 * ((X * Y) ^ 2)ᵀ) := trace_sq_le _
    _ = trace (A * B) := by
      rw [transpose_pow, transpose_mul, hX, hY, pow_two (X * Y), pow_two (Y * X)]
      rw [← Matrix.mul_assoc, trace_mul_cycle]
      simp only [A, B, pow_two, Matrix.mul_assoc]
    _ ≤ trace ((X ^ 2 * Y ^ 2) ^ 2) := by linarith only [hAB]
    _ ≤ trace ((X ^ 2) ^ 2 * (Y ^ 2) ^ 2) :=
      trace_sq_mul_le (by rw [transpose_pow, hX]) (by rw [transpose_pow, hY])
    _ = _ := by rw [← pow_mul, ← pow_mul]

omit [DecidableEq S] in
private lemma rot₃ (X Y Z : Matrix S S ℝ) :
    trace (X * (Y * Z)) = trace (Y * (Z * X)) := by
  rw [trace_mul_comm X, Matrix.mul_assoc]

omit [DecidableEq S] in
private lemma rot₄ (X Y Z T : Matrix S S ℝ) :
    trace (X * (Y * (Z * T))) = trace (Y * (Z * (T * X))) := by
  rw [trace_mul_comm X, Matrix.mul_assoc, Matrix.mul_assoc]

lemma trace_cube_sub (U L : Matrix S S ℝ) :
    trace ((U - L) ^ 3) = trace (U ^ 3) - 3 * trace (U ^ 2 * L) +
      3 * trace (U * L ^ 2) - trace (L ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
  linarith only [rot₃ U U L, rot₃ U L U, rot₃ U L L, rot₃ L U L]

lemma trace_four_sub (U L : Matrix S S ℝ) :
    trace ((U - L) ^ 4) = trace (U ^ 4) - 4 * trace (U ^ 3 * L) +
      4 * trace (U ^ 2 * L ^ 2) + 2 * trace ((U * L) ^ 2) -
      4 * trace (U * L ^ 3) + trace (L ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
  linarith only [rot₄ U U U L, rot₄ U U L U, rot₄ U L U U,
    rot₄ U U L L, rot₄ U L L U, rot₄ L L U U, rot₄ U L U L,
    rot₄ U L L L, rot₄ L U L L, rot₄ L L U L]

end Cubic.Spec
