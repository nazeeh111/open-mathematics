import Cubic.SpecTrace
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The fourth root of the fourth moment serves as an upper bound on the
operator norm. All inequalities below are finite forms of Cauchy–Schwarz.
-/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S]

lemma trace_cs (X Y : Matrix S S ℝ) :
    trace (X * Yᵀ) ^ 2 ≤ trace (X * Xᵀ) * trace (Y * Yᵀ) := by
  simpa only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type,
    pow_two] using sum_mul_sq_le_sq_mul_sq (univ : Finset (S × S))
      (fun p => X p.1 p.2) (fun p => Y p.1 p.2)

lemma trace_outer (x : S → ℝ) (Y : Matrix S S ℝ) :
    trace (vecMulVec x x * Yᵀ) = x ⬝ᵥ Y *ᵥ x := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, vecMulVec_apply,
    mulVec, dotProduct, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma outer_self (x : S → ℝ) : x ⬝ᵥ vecMulVec x x *ᵥ x = (x ⬝ᵥ x) ^ 2 := by
  simp only [mulVec, dotProduct, vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable [DecidableEq S]

lemma even_trace_nonneg {A : Matrix S S ℝ} (hA : Aᵀ = A) (n : ℕ) :
    0 ≤ trace (A ^ (n + n)) := by
  simpa only [transpose_pow, hA, pow_add] using trace_norm_nonneg (A ^ n)

lemma form_upper {A : Matrix S S ℝ} (hA : Aᵀ = A)
    {t : ℝ} (ht : 0 ≤ t) (hst : t ^ 4 = trace (A ^ 4)) (x : S → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ t * (x ⬝ᵥ x) := by
  have hn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have ha := trace_cs (vecMulVec x x) (A ^ 2)
  rw [trace_outer, trace_outer, outer_self, transpose_pow, hA, ← pow_add,
    pow_two A, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA] at ha
  have hb : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (x ⬝ᵥ x) * t ^ 2 := by
    apply le_of_sq_le_sq _ (mul_nonneg hn (sq_nonneg _))
    rw [mul_pow, ← pow_mul, show 2 * 2 = (4 : ℕ) by rfl, hst]
    exact ha
  have hc : (x ⬝ᵥ A *ᵥ x) ^ 2 ≤ (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
    simpa only [dotProduct, pow_two] using sum_mul_sq_le_sq_mul_sq univ x (A *ᵥ x)
  apply le_of_sq_le_sq _ (mul_nonneg ht hn)
  exact hc.trans ((mul_le_mul_of_nonneg_left hb hn).trans_eq (by ring))

/-- Interpolate the fourth moment between the second and sixth. -/
lemma trace_six_lower {A : Matrix S S ℝ} (hA : Aᵀ = A)
    {t : ℝ} (ht : 0 ≤ t) (hst : t ^ 4 = trace (A ^ 4))
    (h₂ : trace (A ^ 2) ≤ t) :
    t ^ 3 * trace (A ^ 4) ≤ trace (A ^ 6) := by
  have h₆ : 0 ≤ trace (A ^ 6) := even_trace_nonneg hA 3
  rcases ht.eq_or_lt with he | hp
  · simpa only [← he, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] using h₆
  have hc := trace_cs A (A ^ 3)
  rw [transpose_pow, hA, ← pow_succ', ← pow_two, ← pow_add] at hc
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = trace (A ^ 4) ^ 2 := by rw [← hst]; ring
    _ ≤ trace (A ^ 2) * trace (A ^ 6) := hc
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ h₆

/-- The coefficient C in Proposition 3.1 of the paper. -/
noncomputable def wheelCoefficient : ℝ := 1 + 22 / (3 * Real.sqrt 3)

private lemma coefficient_eq : wheelCoefficient = 1 + 22 * Real.sqrt 3 / 9 := by
  have h : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  unfold wheelCoefficient
  congr 1
  apply (div_eq_iff (mul_pos (by norm_num : (0 : ℝ) < 3) h).ne').mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma coefficient_lt : wheelCoefficient < 16 / 3 := by
  have h : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [coefficient_eq]
  linarith

private lemma cubic_upper {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 ≤ 2 * Real.sqrt 3 / 9 := by
  let r := Real.sqrt 3
  have h₂ : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₃ : r ^ 3 = 3 * r := by rw [pow_succ, h₂]
  have h₄ : t * r ^ 2 = t * 3 := by rw [h₂]
  have h₅ : 0 ≤ t + 2 * r / 3 :=
    add_nonneg ht (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by norm_num))
  change t - t ^ 3 ≤ 2 * r / 9
  nlinarith only [h₃,h₄,mul_nonneg (sq_nonneg (t - r / 3)) h₅]

lemma moment_scalar {s t d : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : t ^ 3 * s ≤ d) :
    s + 11 * (t * s - d) ≤ wheelCoefficient * s := by
  rw [coefficient_eq]
  linarith only [hd,mul_le_mul_of_nonneg_right (cubic_upper ht) hs]

end Cubic.Spec
