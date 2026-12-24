import Cubic.BicGraph
import Cubic.NormScale

/-! Equality for all cubic graphs at rank one. Only a single
nonzero diagonal coefficient is needed for the factorization. -/
noncomputable section
namespace Cubic

open Finset Matrix
variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
  {H U : Matrix S S ℝ} {d : S → ℝ} {E : Edges V}

private theorem z_factor {c : ℝ} {a : S → ℝ} (he : E.Simple) (h3 : E.CubicGraph)
    (hf : ∀ i j, H i j = c * a i * a j) :
    Z E H = c ^ E.card * (∑ i, a i ^ 3) ^ Fintype.card V := by
  let W : Matrix S S ℝ := Matrix.of fun _ _ => 1
  have h : ∀ i j, H i j = c * a i * a j * W i j := by
    intro i j
    rw [hf]
    exact (mul_one _).symm
  rw [Z_scale he h3 h]
  have eq := (Fintype.prod_sum (fun (_ : V) (i : S) => a i ^ 3)).symm
  simp only [part,W,Matrix.of_apply,prod_const_one,mul_one,eq,prod_const,card_univ]

theorem factor_eq {c : ℝ} {a : S → ℝ} (he : E.Simple) (h3 : E.CubicGraph)
    (hf : ∀ i j, H i j = c * a i * a j) :
    Z E H ^ 6 = Z K33 H ^ Fintype.card V := by
  have hdeg (v : V) : E.deg v = 3 := h3 v
  have hd := Edges.handshake he
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hd
  have hexp : E.card * 6 = 9 * Fintype.card V := by omega
  have hk : K33.card = 9 := by simp [K33,bip,card_product,card_image_of_injective,
    Sum.inl_injective,Sum.inr_injective]
  rw [z_factor he h3 hf,z_factor K33_simple K33_cubic hf,hk,
    Fintype.card_sum,Fintype.card_fin,show (3 : ℕ)+3 = 6 by rfl, mul_pow,mul_pow,
    ← pow_mul,hexp,pow_mul, pow_right_comm _ (Fintype.card V) 6]

theorem diagonal_factor [DecidableEq S] {k : S}
    (he : H = U * Matrix.diagonal d * U.transpose)
    (hk : ∀ j, j ≠ k → d j = 0) :
    ∀ i j, H i j = d k * U i k * U j k := by
  intro i j
  rw [he, Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    ring
  · intro l _ hl
    rw [Matrix.mul_diagonal,hk l hl,mul_zero,zero_mul]
  · exact fun h => (h (mem_univ k)).elim

end Cubic
