import Cubic.SpecCompression
import Cubic.SpecVariance

/-! Average the first two powers of the compressed diagonal perturbation. -/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] {m : S → ℝ} {T : Matrix S S ℝ}

/-- For the centred kernel T = 1 − W this diagonal is W(x, ·) − 1. -/
noncomputable def deviation (T : Matrix S S ℝ) (x : S) : Matrix S S ℝ := diagonal fun i => -T x i

lemma weighted_mul_proj (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, ∑ j, m j * T i j = 0) :
    weighted m T * proj m = 0 := by
  ext i j
  rw [Matrix.mul_apply, zero_apply]
  calc
    _ = Real.sqrt (m i) * (∑ k, m k * T i k) * Real.sqrt (m j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro k _
      rw [weighted_apply, proj_apply]
      calc
        _ = Real.sqrt (m i) * (Real.sqrt (m k) ^ 2 * T i k) * Real.sqrt (m j) := by ring
        _ = _ := by rw [Real.sq_sqrt (hm k)]
    _ = 0 := by rw [hr, mul_zero, zero_mul]

lemma mean_deviation (hT : Tᵀ = T) (hr : ∀ i, ∑ j, m j * T i j = 0) :
    (∑ x, m x • deviation T x) = 0 := by
  ext i j
  rw [Matrix.sum_apply, zero_apply]
  by_cases hij : i = j
  · subst j
    calc
      _ = -(∑ x, m x * T i x) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro x _
        rw [Matrix.smul_apply, smul_eq_mul, deviation, diagonal_apply_eq, mul_neg,
          ← transpose_apply T i x, hT]
      _ = 0 := by rw [hr, neg_zero]
  · simp [Matrix.smul_apply, deviation, diagonal_apply_ne _ hij]

lemma mean_deviation_sq (hT : Tᵀ = T) (m : S → ℝ) :
    (∑ x, m x • deviation T x ^ 2) = diagonal fun i => ∑ x, m x * T i x ^ 2 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    apply sum_congr rfl
    intro x _
    rw [Matrix.smul_apply, smul_eq_mul, deviation, diagonal_pow, diagonal_apply_eq,
      Pi.pow_apply, neg_sq, ← transpose_apply T i x, hT]
  · simp [Matrix.smul_apply, deviation, diagonal_pow, diagonal_apply_ne _ hij]

lemma mean_deviation_proj (hm : ∀ i, 0 ≤ m i) (hT : Tᵀ = T) :
    (∑ x, m x • (deviation T x * proj m * deviation T x)) = weighted m T ^ 2 := by
  ext i j
  rw [Matrix.sum_apply, weighted_sq hm hT, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Matrix.smul_apply, smul_eq_mul, deviation, mul_diagonal, diagonal_mul, proj_apply,
    ← transpose_apply T i x, ← transpose_apply T j x, hT]
  ring

omit [DecidableEq S] in
private lemma mean_trace (m : S → ℝ) (Q : Matrix S S ℝ) (Y : S → Matrix S S ℝ) :
    (∑ x, m x * trace (Q * Y x)) = trace (Q * ∑ x, m x • Y x) := by
  simp only [Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]

private lemma fourth_diag_nonneg {A : Matrix S S ℝ} (hA : Aᵀ = A) (i : S) :
    0 ≤ (A ^ 4) i i := by
  have h : (A ^ 2)ᵀ = A ^ 2 := by rw [transpose_pow, hA]
  rw [show 4 = (2 : ℕ) + 2 by rfl, pow_add, Matrix.mul_apply]
  apply sum_nonneg
  intro j _
  rw [← transpose_apply (A ^ 2) i j, h]
  exact mul_self_nonneg _

private lemma trace_diagonal_upper {A : Matrix S S ℝ} (hA : Aᵀ = A)
    {v : S → ℝ} {t : ℝ} (hv : ∀ i, v i ≤ t) :
    trace (A ^ 4 * diagonal v) ≤ t * trace (A ^ 4) := by
  rw [trace, trace, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [diag_apply, diag_apply, mul_diagonal, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv i) (fourth_diag_nonneg hA i)

/-- The shift by the projection contributes exactly minus the sixth moment. -/
lemma mean_compressed {A P U : Matrix S S ℝ} {F : S → Matrix S S ℝ}
    (hp : ∑ i, m i = 1) (hA : Aᵀ = A) (hAP : A * P = A) (hPA : P * A = A)
    (h₂ : P * P = P) (hP : P = 1 - U)
    (h₀ : (∑ x, m x • F x) = 0) (hc : (∑ x, m x • (F x * U * F x)) = A ^ 2)
    {v : S → ℝ} (hd : (∑ x, m x • F x ^ 2) = diagonal v) {t : ℝ} (hv : ∀ i, v i ≤ t) :
    (∑ x, m x * (trace (A ^ 4) + 4 * trace (A ^ 4 * (P * F x * P)) +
      11 * trace (A ^ 4 * (P * F x * P) ^ 2))) ≤
      trace (A ^ 4) + 11 * (t * trace (A ^ 4) - trace (A ^ 6)) := by
  have hq : A ^ 4 * P = A ^ 4 := by
    rw [show 4 = (3 : ℕ) + 1 by rfl, pow_succ, Matrix.mul_assoc, hAP]
  have hq' : P * A ^ 4 = A ^ 4 := by
    rw [show 4 = (3 : ℕ) + 1 by rfl, pow_succ', ← Matrix.mul_assoc, hPA]
  simp_rw [compression_square hq hq' h₂ hP, compression_linear hq hq']
  calc
    _ = (∑ x, m x) * trace (A ^ 4) +
          4 * (∑ x, m x * trace (A ^ 4 * F x)) +
          11 * ((∑ x, m x * trace (A ^ 4 * F x ^ 2)) -
            (∑ x, m x * trace (A ^ 4 * (F x * U * F x)))) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, Finset.mul_sum  _ _ _,
        ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      rw [hp, one_mul, mean_trace m (A ^ 4) F, h₀, mul_zero, trace_zero, mul_zero, add_zero,
        mean_trace m (A ^ 4) (fun x => F x ^ 2), hd,
        mean_trace m (A ^ 4) (fun x => F x * U * F x), hc, ← pow_add,
        show 4 + 2 = (6 : ℕ) by rfl]
      linarith only [trace_diagonal_upper hA hv]

end Cubic.Spec
