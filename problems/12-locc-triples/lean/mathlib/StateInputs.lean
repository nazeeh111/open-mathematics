import Born

/-!
Amplitudes in Alice-first order. The input is an arbitrary complex array
with a maximally mixed Alice marginal and zero pairwise inner products.
This module derives both normalization and the matrix premises.
-/

open Matrix

namespace LOCC.QuquartTree

abbrev Amplitudes := Fin 3 → Fin 4 → Fin 4 → ℂ

def asMatrices (ψ : Amplitudes) : Input :=
  fun i => Matrix.of fun b a => ψ i a b

def exchanged (ψ : Amplitudes) : Amplitudes := fun i a b => ψ i b a

theorem asMatrices_exchanged (ψ : Amplitudes) :
    asMatrices (exchanged ψ) = (fun i => (asMatrices ψ i)ᵀ) := rfl

theorem marginal_matrix (ψ : Amplitudes)
    (mixed : ∀ i a c, ∑ b, ψ i a b * star (ψ i c b) =
      if a = c then (1/4:ℂ) else 0) :
    ∀ i, (asMatrices ψ i)ᴴ * asMatrices ψ i = (1/4:ℂ) • (1:Gate) := by
  intro i
  apply Matrix.ext
  intro a c
  simpa [asMatrices, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm,
    ite_mul, mul_ite] using mixed i c a

theorem amplitude_norm (ψ : Amplitudes)
    (mixed : ∀ i a c, ∑ b, ψ i a b * star (ψ i c b) =
      if a = c then (1/4:ℂ) else 0) :
    ∀ i, ∑ a, ∑ b, Complex.normSq (ψ i a b) = 1 := by
  intro i
  apply Complex.ofReal_injective
  change ((∑ a, ∑ b, Complex.normSq ((asMatrices ψ i) b a) : ℝ) : ℂ) = _
  rw [← weight_formula, weight, marginal_matrix ψ mixed, trace_smul, trace_one]
  norm_num

theorem amplitudes_orthogonal (ψ : Amplitudes)
    (orthogonal : ∀ i j, i ≠ j → ∑ a, ∑ b, star (ψ i a b) * ψ j a b = 0) :
    ∀ i j, i ≠ j → trace ((asMatrices ψ i)ᴴ * asMatrices ψ j) = 0 := by
  intro i j ne
  simpa only [asMatrices, trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply] using orthogonal i j ne

#print axioms amplitude_norm
#print axioms amplitudes_orthogonal
end LOCC.QuquartTree
