import Cubic.SpecTrace

/-! Traces of powers of a projection minus a positive semidefinite matrix. -/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S]

/-- Positivity tested simultaneously on the rows of any matrix. -/
def TrPositive (L : Matrix S S ℝ) : Prop := ∀ X : Matrix S S ℝ, 0 ≤ trace (X * L * Xᵀ)

lemma TrPositive.congr {L : Matrix S S ℝ} (h : TrPositive L) (B : Matrix S S ℝ) :
    TrPositive (B * L * Bᵀ) := by
  intro X
  simpa only [transpose_mul, Matrix.mul_assoc] using h (X * B)

lemma TrPositive.projection {L U : Matrix S S ℝ} (h : TrPositive L)
    (hU : Uᵀ = U) (hUU : U * U = U) : 0 ≤ trace (U * L) := by
  have t := h U
  rwa [hU, trace_mul_cycle, hUU] at t

variable [DecidableEq S]

private lemma projection_powers {U : Matrix S S ℝ} (h : U * U = U) :
    U ^ 2 = U ∧ U ^ 3 = U ∧ U ^ 4 = U := by
  simp only [pow_succ, pow_zero, one_mul, h, and_self]

/-- The mixed moments of a projection and a positive matrix integrate
the nonnegative polynomial `x * (x-r)^2`. -/
lemma mixed_moments {L U : Matrix S S ℝ} (h : TrPositive L) (hL : Lᵀ = L)
    (hU : Uᵀ = U) (hUU : U * U = U) (r : ℝ) :
    0 ≤ trace (U * L ^ 3) - 2 * r * trace (U * L ^ 2) + r ^ 2 * trace (U * L) := by
  have t := (h.congr (L - r • (1 : Matrix S S ℝ))).projection hU hUU
  simp only [transpose_sub, transpose_smul, transpose_one, hL, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, Matrix.mul_assoc, trace_sub,
    trace_smul, smul_eq_mul] at t
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  linarith only [t]

/-- The trace of the cube is bounded by the trace of the projection. -/
lemma projection_cube_le {L U : Matrix S S ℝ} (h : TrPositive L) (hL : Lᵀ = L)
    (hU : Uᵀ = U) (hUU : U * U = U) :
    trace ((U - L) ^ 3) ≤ trace U := by
  have h₃ : TrPositive (L ^ 3) := by
    simpa only [hL, pow_succ, pow_zero, one_mul] using h.congr L
  have t := h₃.projection (U := 1 - U)
    (by rw [transpose_sub, transpose_one, hU])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hUU, sub_self, sub_zero])
  rw [sub_mul, one_mul, trace_sub] at t
  obtain ⟨hu₂, hu₃, -⟩ := projection_powers hUU
  rw [trace_cube_sub, hu₂, hu₃]
  linarith only [t, mixed_moments h hL hU hUU (3/2), h.projection hU hUU]

/-- The fourth moment costs at most the separate fourth moments. -/
lemma projection_four_le {L U : Matrix S S ℝ} (h : TrPositive L) (hL : Lᵀ = L)
    (hU : Uᵀ = U) (hUU : U * U = U) :
    trace ((U - L) ^ 4) ≤ trace U + trace (L ^ 4) := by
  obtain ⟨hu₂, hu₃, hu₄⟩ := projection_powers hUU
  have hsq := trace_sq_mul_le hU hL
  rw [hu₂] at hsq
  have hc := trace_norm_nonneg (U * L)
  rw [transpose_mul, hU, hL, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    hUU, Matrix.mul_assoc, ← pow_two] at hc
  rw [trace_four_sub, hu₂, hu₃, hu₄]
  linarith only [mixed_moments h hL hU hUU 1, hsq, hc]

end Cubic.Spec
