import Cubic.IrregularProduct
import Cubic.IrregularMechanism
import Cubic.IrregularRank
import Cubic.Norm

/-! A separate check of the irregular obstruction in Section 6. -/
noncomputable section
namespace Cubic.Irregular
open Matrix Finset

theorem hermitian : M.IsHermitian := by
  rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
  exact Matrix.ext fun i j => symmetric j i

theorem inertia : (univ.filter fun i => 0 < hermitian.eigenvalues i).card = 1 ∧
    (univ.filter fun i => hermitian.eigenvalues i < 0).card = 2 ∧
    (univ.filter fun i => hermitian.eigenvalues i = 0).card = 3 := by
  obtain ⟨_,he,hd⟩ := real_diagonalization hermitian
  have hp := one_positive he hd
  exact ⟨hp,counts hp (hermitian.rank_eq_card_non_zero_eigs.symm.trans rank_three)⟩

/-- A strict reversal of the degree-dependent comparison. -/
theorem obstruction : G.Simple ∧ (∀ v, G.deg v = ![2,3,4,1,1,1] v) ∧
    (∀ e ∈ G, G.deg e.1 * G.deg e.2 ∣ 24) ∧
    (∀ i j, 0 < M i j) ∧ (univ.filter fun i => 0 < hermitian.eigenvalues i).card = 1 ∧
    (∏ e ∈ G, Z (bip (G.deg e.1) (G.deg e.2)) M ^ (24 / (G.deg e.1 * G.deg e.2))) <
      Z G M ^ 24 :=
  ⟨valid.1,valid.2.2.1,valid.2.2.2,positive,inertia.1,reversal⟩

end Cubic.Irregular
