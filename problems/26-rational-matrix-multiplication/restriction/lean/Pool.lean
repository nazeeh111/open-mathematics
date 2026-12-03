import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators

namespace SelectedPools

variable {K : Type*} [Field K]
variable {M V : Type*} [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]

/-- Restricting an injective coordinate map to a set containing its support
preserves injectivity and bounds the dimension by the number of selected slots. -/
theorem finrank_le_selected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (c : M →ₗ[K] (ι → K))
    (hc : Function.Injective c)
    (h : ∀ x i, i ∉ S → c x i = 0) :
    Module.finrank K M ≤ S.card := by
  let cS : M →ₗ[K] (S → K) := LinearMap.pi fun i => (LinearMap.proj i.val).comp c
  have hcS : Function.Injective cS := by
    intro x y hxy
    apply hc
    funext i
    by_cases hi : i ∈ S
    · exact congrFun hxy ⟨i, hi⟩
    · rw [h x i hi, h y i hi]
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hcS

/-- A common injective copy of a subspace in each pool needs at least its
dimension in selected slots per pool, when the image is supported there
in the corresponding output basis. -/
theorem count_selected_in_output_bases
    {P : Type*} [Fintype P] {ι : P → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (D : Submodule K M) (φ : D →ₗ[K] V) (hφ : Function.Injective φ)
    (basis : ∀ p, Basis (ι p) K V) (S : ∀ p, Finset (ι p))
    (h : ∀ p x i, i ∉ S p → (basis p).equivFun (φ x) i = 0) :
    Fintype.card P * Module.finrank K D ≤ ∑ p, (S p).card := by
  calc
    Fintype.card P * Module.finrank K D = ∑ _ : P, Module.finrank K D := by
      simp
    _ ≤ ∑ p, (S p).card := by
      apply Finset.sum_le_sum
      intro p _
      exact finrank_le_selected (S p) ((basis p).equivFun.toLinearMap.comp φ)
        ((basis p).equivFun.injective.comp hφ) (h p)

/-- Three output pools contribute a total of at least three times
the dimension of the common subspace. -/
theorem three_pool_bound
    {ι : Fin 3 → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (D : Submodule K M) (φ : D →ₗ[K] V) (hφ : Function.Injective φ)
    (basis : ∀ p, Basis (ι p) K V) (S : ∀ p, Finset (ι p))
    (h : ∀ p x i, i ∉ S p → (basis p).equivFun (φ x) i = 0) :
    3 * Module.finrank K D ≤ ∑ p, (S p).card := by
  simpa using count_selected_in_output_bases D φ hφ basis S h

/-- It suffices to show that the image of the common copy lies in the span
of the selected basis vectors of each pool. -/
theorem count_selected_of_range_le_span
    {P : Type*} [Fintype P] {ι : P → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (D : Submodule K M) (φ : D →ₗ[K] V) (hφ : Function.Injective φ)
    (basis : ∀ p, Basis (ι p) K V) (S : ∀ p, Finset (ι p))
    (h : ∀ p, LinearMap.range φ ≤ Submodule.span K (basis p '' (S p : Set (ι p)))) :
    Fintype.card P * Module.finrank K D ≤ ∑ p, (S p).card := by
  apply count_selected_in_output_bases D φ hφ basis S
  intro p x i hi
  let q : V →ₗ[K] K := (LinearMap.proj i).comp (basis p).equivFun.toLinearMap
  have hspan : Submodule.span K (basis p '' (S p : Set (ι p))) ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change (basis p).equivFun (basis p j) i = 0
    rw [Basis.equivFun_self, if_neg]
    exact fun he => hi (he ▸ hj)
  exact hspan (h p ⟨x, rfl⟩)

#print axioms finrank_le_selected
#print axioms count_selected_in_output_bases
#print axioms three_pool_bound
#print axioms count_selected_of_range_le_span

end SelectedPools
