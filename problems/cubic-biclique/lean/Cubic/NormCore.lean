import Cubic.Base
import Cubic.NormVariational
import Cubic.NormMatrix

/-! Normalization from a diagonal representation of the interaction form. -/

noncomputable section

namespace Cubic.Normalization

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {H U : Matrix S S ℝ} {d a : S → ℝ} {c : ℝ}

private lemma center_psd (hc : 0 < c)
    (hform : ∀ y, y ⬝ᵥ H *ᵥ y ≤ c * (a ⬝ᵥ y) ^ 2)
    (f : S → ℝ) : 0 ≤ f ⬝ᵥ centered (kernel H a c) *ᵥ f := by
  let D := diagonal (fun i => (a i)⁻¹)
  have he : centered (kernel H a c) = D * difference H a c * D :=
    Matrix.ext fun i j => (kernel_centered hc i j).symm
  rw [he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec f D, ← mulVec_transpose,
    show Dᵀ = D from diagonal_transpose _]
  exact difference_nonneg hc hform (D *ᵥ f)

/-- A nonzero nonnegative symmetric interaction with at most one positive
diagonal direction admits a normalized kernel, including on zero rows. -/
theorem of_diagonalization (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j) (h : ∃ i j, 0 < H i j)
    (he : H = U * diagonal d * Uᵀ) {k : S} (hk : ∀ i, i ≠ k → d i ≤ 0) :
    ∃ (a : S → ℝ) (c : ℝ) (W : Matrix S S ℝ),
      0 < c ∧ (∀ i, 0 ≤ a i) ∧ Normal W (fun i => a i ^ 3) ∧
      ∀ i j, H i j = c * a i * a j * W i j := by
  obtain ⟨a, c, hc, ha, ha3, hx⟩ := exists_vector hs hn h
  have hxa : (fun i => a i ^ 2) ⬝ᵥ a = 1 := by
    change ∑ i, a i ^ 2 * a i = 1
    simpa only [← pow_succ] using ha3
  have hsym (i j : S) : H i j = H j i := congrFun (congrFun hs j) i
  have hform := form_upper hs he hk hc hxa hx
  have hf := kernel_factor hsym (zero_row hn hx hform) hc
  refine ⟨a, c, kernel H a c, hc, ha, ?_, hf⟩
  exact ⟨kernel_nonneg hn ha hc, kernel_symm hsym a c, fun i => pow_nonneg (ha i) _,
    ha3, kernel_row hc ha3 hx hf, center_psd hc hform⟩

end Cubic.Normalization
