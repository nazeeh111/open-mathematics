import Cubic.SpecMoment
import Cubic.SpecProjection

/-!
Pass between kernels and ordinary symmetric matrices by placing square roots of
the vertex weights on the two sides. This works even at vertices of weight zero.
-/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S]

/-- Positive semidefiniteness stated in terms of real quadratic forms. -/
def QuadPos (T : Matrix S S ℝ) : Prop := ∀ x : S → ℝ, 0 ≤ x ⬝ᵥ T *ᵥ x

lemma QuadPos.trPositive {T : Matrix S S ℝ} (h : QuadPos T) : TrPositive T := by
  intro X
  apply sum_nonneg
  intro i _
  change 0 ≤ (X * T * Xᵀ) i i
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simpa only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec] using h (X i)

variable [DecidableEq S]

noncomputable def rootDiag (m : S → ℝ) : Matrix S S ℝ := diagonal fun i => Real.sqrt (m i)

noncomputable def weighted (m : S → ℝ) (T : Matrix S S ℝ) : Matrix S S ℝ :=
  rootDiag m * T * rootDiag m

/-- The rank-one matrix associated with a probability measure. -/
noncomputable def proj (m : S → ℝ) : Matrix S S ℝ := vecMulVec (fun i => Real.sqrt (m i))
  (fun i => Real.sqrt (m i))

variable {m : S → ℝ} {T : Matrix S S ℝ}

omit [Fintype S] in
lemma rootDiag_symm (m : S → ℝ) : (rootDiag m)ᵀ = rootDiag m := by
  simp [rootDiag]

lemma rootDiag_sq (hm : ∀ i, 0 ≤ m i) : rootDiag m ^ 2 = diagonal m := by
  simp only [rootDiag, diagonal_pow]
  apply congrArg (diagonal : (S → ℝ) → Matrix S S ℝ)
  funext i
  exact Real.sq_sqrt (hm i)

lemma weighted_apply (m : S → ℝ) (T : Matrix S S ℝ) (i j : S) :
    weighted m T i j = Real.sqrt (m i) * T i j * Real.sqrt (m j) := by
  rw [weighted, rootDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma weighted_symm (hT : Tᵀ = T) (m : S → ℝ) : (weighted m T)ᵀ = weighted m T := by
  simp only [weighted, transpose_mul, hT, rootDiag_symm, Matrix.mul_assoc]

lemma weighted_pos (hT : QuadPos T) (m : S → ℝ) : TrPositive (weighted m T) := by
  simpa only [weighted, rootDiag_symm] using hT.trPositive.congr (rootDiag m)

omit [Fintype S] [DecidableEq S] in
lemma proj_apply (m : S → ℝ) (i j : S) :
    proj m i j = Real.sqrt (m i) * Real.sqrt (m j) := rfl

omit [Fintype S] [DecidableEq S] in
lemma proj_symm (m : S → ℝ) : (proj m)ᵀ = proj m := by
  ext i j
  rw [transpose_apply, proj_apply, proj_apply, mul_comm]

omit [DecidableEq S] in
lemma trace_proj (hm : ∀ i, 0 ≤ m i) (hp : ∑ i, m i = 1) : trace (proj m) = 1 := by
  simp only [trace, diag_apply, proj_apply, ← pow_two, Real.sq_sqrt (hm _), hp]

omit [DecidableEq S] in
lemma proj_mul_self (hm : ∀ i, 0 ≤ m i) (hp : ∑ i, m i = 1) :
    proj m * proj m = proj m := by
  ext i j
  rw [Matrix.mul_apply, proj_apply]
  calc
    _ = ∑ k, Real.sqrt (m i) * m k * Real.sqrt (m j) := by
      apply sum_congr rfl
      intro k _
      rw [proj_apply, proj_apply, ← mul_assoc, mul_assoc _ (Real.sqrt (m k)) (Real.sqrt (m k)),
        ← pow_two, Real.sq_sqrt (hm k)]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hp, mul_one]

lemma weighted_sq (hm : ∀ i, 0 ≤ m i) (hT : Tᵀ = T) (i j : S) :
    (weighted m T ^ 2) i j = Real.sqrt (m i) * (∑ k, m k * T i k * T j k) *
      Real.sqrt (m j) := by
  rw [pow_two, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  have h : T k j = T j k := by rw [← transpose_apply T j k, hT]
  rw [weighted_apply, weighted_apply, h]
  calc
    _ = Real.sqrt (m i) * (Real.sqrt (m k) ^ 2 * T i k * T j k) * Real.sqrt (m j) := by ring
    _ = _ := by rw [Real.sq_sqrt (hm k)]

lemma weighted_trace_two (hm : ∀ i, 0 ≤ m i) (hT : Tᵀ = T) :
    trace (weighted m T ^ 2) = ∑ i, m i * ∑ k, m k * T i k ^ 2 := by
  apply sum_congr rfl
  intro i _
  rw [diag_apply, weighted_sq hm hT, mul_right_comm, ← pow_two, Real.sq_sqrt (hm i)]
  simp only [pow_two, mul_assoc]

lemma weighted_trace_three (hm : ∀ i, 0 ≤ m i) (hT : Tᵀ = T) :
    trace (weighted m T ^ 3) = ∑ i, m i * ∑ j, m j * ∑ k, m k * T i j * T i k * T j k := by
  rw [show 3 = (2 : ℕ) + 1 by rfl, pow_succ]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have h : T j i = T i j := by rw [← transpose_apply T i j, hT]
  rw [weighted_sq hm hT, weighted_apply, h]
  calc
    _ = Real.sqrt (m i) ^ 2 * (Real.sqrt (m j) ^ 2 *
        (T i j * ∑ k, m k * T i k * T j k)) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (hm i), Real.sq_sqrt (hm j), Finset.mul_sum]
      congr 2
      apply sum_congr rfl
      intro k _
      ring

lemma weighted_trace_four (hm : ∀ i, 0 ≤ m i) (hT : Tᵀ = T) :
    trace (weighted m T ^ 4) =
      ∑ i, m i * ∑ j, m j * (∑ k, m k * T i k * T j k) ^ 2 := by
  have h : (weighted m T ^ 2)ᵀ = weighted m T ^ 2 := by rw [transpose_pow, weighted_symm hT]
  rw [show 4 = (2 : ℕ) + 2 by rfl, pow_add]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← transpose_apply (weighted m T ^ 2) i j, h, ← pow_two, weighted_sq hm hT,
    mul_pow, mul_pow, Real.sq_sqrt (hm i), Real.sq_sqrt (hm j)]
  ring

end Cubic.Spec
