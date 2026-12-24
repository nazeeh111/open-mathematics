import Cubic.Diagonal
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Specialize Mathlib's spectral theorem to the real matrix,
counting positive entries of the full diagonal with multiplicity. -/
noncomputable section
namespace Cubic
open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] {H : Matrix S S ℝ}

omit [Fintype S] [DecidableEq S] in
theorem transpose_real (hs : H.IsHermitian) : Hᵀ = H := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hs.eq

omit [Fintype S] [DecidableEq S] in
theorem symmetric_entries (hs : H.IsHermitian) : ∀ i j, H i j = H j i :=
  fun i j => congrArg (fun A : Matrix S S ℝ => A j i) (transpose_real hs)

theorem real_diagonalization (hs : H.IsHermitian) :
    ∃ U : Matrix S S ℝ, H = U * diagonal hs.eigenvalues * Uᵀ ∧
      Uᵀ * H * U = diagonal hs.eigenvalues := by
  refine ⟨(hs.eigenvectorUnitary : Matrix S S ℝ),?_,?_⟩
  · simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using hs.spectral_theorem
  · simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using hs.star_mul_self_mul_eq_diagonal

/-- Zero rows stay in the spin type. They have mass zero. -/
theorem normalize (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (Finset.univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    ∃ (a : S → ℝ) (c : ℝ) (W : Matrix S S ℝ),
      0 < c ∧ (∀ i, 0 ≤ a i) ∧ Normal W (fun i => a i ^ 3) ∧
      ∀ i j, H i j = c * a i * a j * W i j := by
  obtain ⟨_,hu,hd⟩ := real_diagonalization hs
  exact normalize_diagonal (transpose_real hs) hn hu hd hone

end Cubic
