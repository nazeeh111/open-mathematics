import Cubic.Strict
import Mathlib.Data.Matrix.Rank

/-! A pointwise rank-one factorization precludes rank greater than one. -/
noncomputable section
namespace Cubic

theorem nonfactor {S : Type*} [Fintype S] {H : Matrix S S ℝ} (hr : 1 < H.rank)
    (c : ℝ) (a : S → ℝ) : ¬ ∀ i j, H i j = c * a i * a j := by
  intro he
  let L : Matrix S Unit ℝ := Matrix.of fun i _ => c * a i
  let R : Matrix Unit S ℝ := Matrix.of fun _ j => a j
  have h : H = L * R := by
    ext i j
    simp [L,R,Matrix.mul_apply,he]
  have h₁ : L.rank ≤ 1 := by simpa using Matrix.rank_le_card_width L
  apply not_le.mpr hr
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans h₁

end Cubic
