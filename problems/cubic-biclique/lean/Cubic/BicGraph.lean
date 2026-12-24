import Cubic.Facts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The benchmark as a graph, with exactly the same partition function
definition as for the input graph. -/
noncomputable section
namespace Cubic
open Finset Sum

/-- The two types in the disjoint sum distinguish the two parts. -/
noncomputable def bip (a b : ℕ) : Edges (Fin a ⊕ Fin b) :=
  ((univ : Finset (Fin a)).image inl) ×ˢ ((univ : Finset (Fin b)).image inr)

noncomputable def K33 : Edges (Fin 3 ⊕ Fin 3) := bip 3 3

theorem bip_simple (a b : ℕ) : (bip a b).Simple := by
  rintro ⟨u,v⟩ huv
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  simp [bip]

theorem K33_simple : K33.Simple := bip_simple 3 3

theorem K33_cubic : K33.CubicGraph := by
  intro v
  rw [← Edges.card_nbr K33_simple]
  cases v with
  | inl i =>
    have h : K33.nbr (inl i) = (univ : Finset (Fin 3)).image inr := by
      ext v
      cases v <;> simp [Edges.Adj, K33, bip]
    rw [h,card_image_of_injective _ inr_injective,card_univ,Fintype.card_fin]
  | inr i =>
    have h : K33.nbr (inr i) = (univ : Finset (Fin 3)).image inl := by
      ext v
      cases v <;> simp [Edges.Adj, K33, bip]
    rw [h,card_image_of_injective _ inl_injective,card_univ,Fintype.card_fin]

theorem bip_part {S : Type*} [Fintype S] (H : Matrix S S ℝ) (a b : ℕ) :
    Z (bip a b) H = bic H (fun _ => 1) (fun _ => 1) a b := by
  unfold Z part
  rw [bic_expand, ← (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) S).symm.sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [prod_const_one, one_mul, bip, prod_product, prod_image inl_injective.injOn,
    prod_image inr_injective.injOn, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]

theorem Z_K33 {S : Type*} [Fintype S] (H : Matrix S S ℝ) :
    Z K33 H = bic H (fun _ => 1) (fun _ => 1) 3 3 :=
  bip_part H 3 3

end Cubic
