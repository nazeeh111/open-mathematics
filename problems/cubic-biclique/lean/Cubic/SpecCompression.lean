import Cubic.SpecTrace

/-!
Bound the fourth power after compressing a diagonal perturbation by the
projection perpendicular to the constant vector.
-/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Right multiplication contracts the Frobenius norm. -/
def Contract (B : Matrix S S ℝ) : Prop :=
  ∀ X : Matrix S S ℝ, trace (X * B * (X * B)ᵀ) ≤ trace (X * Xᵀ)

omit [DecidableEq S] in
lemma Contract.mul {A B : Matrix S S ℝ} (hA : Contract A) (hB : Contract B) :
    Contract (A * B) := by
  intro X
  rw [← Matrix.mul_assoc]
  exact (hB _).trans (hA _)

omit [DecidableEq S] in
lemma contract_proj {P : Matrix S S ℝ} (hp : Pᵀ = P) (h₂ : P * P = P) :
    Contract P := by
  intro X
  have t := trace_norm_nonneg (X - X * P)
  simp only [transpose_sub, transpose_mul, hp, sub_mul, mul_sub, trace_sub,
    ← Matrix.mul_assoc, Matrix.mul_assoc X P P, h₂] at t
  rw [transpose_mul, hp, ← Matrix.mul_assoc, Matrix.mul_assoc X P P, h₂]
  linarith only [t]

lemma contract_diag {f : S → ℝ} (hf : ∀ i, f i ^ 2 ≤ 1) : Contract (diagonal f) := by
  intro X
  simp only [trace, diag_apply]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [transpose_apply, Matrix.mul_diagonal]
  rw [← pow_two, ← pow_two, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (hf j)

private lemma trace_pair (X : Matrix S S ℝ) {B : Matrix S S ℝ} (hB : Bᵀ = B)
    (i j : ℕ) :
    trace (X * B ^ i * (X * B ^ j)ᵀ) = trace (Xᵀ * X * B ^ (i+j)) := by
  rw [transpose_mul, transpose_pow, hB, ← Matrix.mul_assoc, trace_mul_cycle, pow_add]
  simp only [Matrix.mul_assoc]

private lemma trace_polynomial (Q B : Matrix S S ℝ) :
    trace (Q * (1 + B) ^ 4) = trace Q + 4 * trace (Q * B) + 6 * trace (Q * B ^ 2)
      + 4 * trace (Q * B ^ 3) + trace (Q * B ^ 4) := by
  simp only [pow_succ, pow_zero, add_mul, mul_add, one_mul, mul_one, trace_add, Matrix.mul_assoc]
  ring

lemma trace_polynomial_le (X : Matrix S S ℝ) {B : Matrix S S ℝ}
    (hB : Bᵀ = B) (hc : Contract B) :
    trace (Xᵀ * X * (1 + B) ^ 4) ≤
      trace (Xᵀ * X) + 4 * trace (Xᵀ * X * B) + 11 * trace (Xᵀ * X * B ^ 2) := by
  have h₄ := hc (X * B ^ 1)
  rw [Matrix.mul_assoc X (B ^ 1) B, ← pow_succ, trace_pair X hB, trace_pair X hB] at h₄
  have h₃ := trace_norm_nonneg (X * B ^ 1 - X * B ^ 2)
  rw [transpose_sub, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
    trace_pair X hB, trace_pair X hB, trace_pair X hB, trace_pair X hB] at h₃
  rw [trace_polynomial]
  norm_num at h₃ h₄
  linarith only [h₃, h₄]

lemma sandwich_four (D A : Matrix S S ℝ) :
    trace ((D * A * D) ^ 4) = trace ((A * D ^ 2) ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [trace_mul_comm D]
  simp only [Matrix.mul_assoc]

private lemma trace_proj_right {X P : Matrix S S ℝ} (h : P * X = X) :
    trace ((X * P) ^ 4) = trace (X ^ 4) := by
  have he : ∀ n : ℕ, (X * P) ^ (n+1) = X ^ (n+1) * P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← Matrix.mul_assoc, Matrix.mul_assoc _ P X, h, ← pow_succ]
  rw [show 4 = (3 : ℕ) + 1 by rfl, he, pow_succ', trace_mul_cycle, h]

lemma compress_trace {A P : Matrix S S ℝ} (hAP : A * P = A) (hPA : P * A = A)
    (F : Matrix S S ℝ) :
    trace ((A * (1 + F)) ^ 4) = trace ((A * (1 + P * F * P)) ^ 4) := by
  have he : A * (1 + P * F * P) = A * (1 + F) * P := by
    simp only [mul_add, mul_one, add_mul, ← Matrix.mul_assoc, hAP]
  rw [he, trace_proj_right (X := A * (1 + F)) (P := P) (by rw [← Matrix.mul_assoc, hPA])]

lemma compression_upper {A P F : Matrix S S ℝ} (hA : Aᵀ = A) (hp : Pᵀ = P)
    (h₂ : P * P = P) (hAP : A * P = A) (hPA : P * A = A)
    (hF : Fᵀ = F) (hc : Contract F) :
    trace ((A * (1 + F)) ^ 4) ≤ trace (A ^ 4) + 4 * trace (A ^ 4 * (P * F * P))
      + 11 * trace (A ^ 4 * (P * F * P) ^ 2) := by
  have hB : (P * F * P)ᵀ = P * F * P := by
    simp only [transpose_mul, hp, hF, Matrix.mul_assoc]
  have hY : (1 + P * F * P)ᵀ = 1 + P * F * P := by rw [transpose_add, transpose_one, hB]
  have cp := contract_proj hp h₂
  have t := trace_polynomial_le (A ^ 2) hB ((cp.mul hc).mul cp)
  rw [transpose_pow, hA, ← pow_add, show 2 + 2 = (4 : ℕ) by rfl] at t
  rw [compress_trace hAP hPA]
  exact (trace_four_mul_le hA hY).trans t

omit [DecidableEq S] in
lemma compression_linear {Q P : Matrix S S ℝ} (hp : Q * P = Q) (ph : P * Q = Q)
    (F : Matrix S S ℝ) : trace (Q * (P * F * P)) = trace (Q * F) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, trace_mul_cycle, ph]

lemma compression_square {Q P U : Matrix S S ℝ} (hp : Q * P = Q) (ph : P * Q = Q)
    (h₂ : P * P = P) (hP : P = 1 - U) (F : Matrix S S ℝ) :
    trace (Q * (P * F * P) ^ 2) = trace (Q * F ^ 2) - trace (Q * (F * U * F)) := by
  have he : (P * F * P) ^ 2 = P * (F * P * F) * P := by
    rw [pow_two]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc (P * F) P P, h₂]
  rw [he, compression_linear hp ph, hP, mul_sub, mul_one, sub_mul, mul_sub,
    trace_sub, pow_two]

end Cubic.Spec
