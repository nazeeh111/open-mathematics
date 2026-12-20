import Direct.WeakMark

/-! Dimension of a projection after conditioning arbitrary raw blocks. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

open Module LinearMap
variable {B V Y : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
  [AddCommGroup Y] [Module Bit Y] [FiniteDimensional Bit Y]

variable (f : B → V →ₗ[Bit] Y)

def coord (S : Finset B) : V →ₗ[Bit] (S → Y) := LinearMap.pi fun i => f i

def fixed (S : Finset B) := LinearMap.ker (coord f S)

def dim (S : Finset B) := finrank Bit (LinearMap.range (coord f S))

def joint (M S : Finset B) := (coord f S).domRestrict (fixed f M)

def leftDim (M S : Finset B) := finrank Bit (LinearMap.range (joint f M S))

def loss (S : Finset B) := finrank Bit Y * S.card - dim f S

omit [FiniteDimensional Bit V] [FiniteDimensional Bit Y] in
theorem mem_fixed (S : Finset B) (v : V) : v ∈ fixed f S ↔ ∀ i ∈ S, f i v = 0 := by
  rw [fixed,mem_ker]
  simp [coord,funext_iff]

omit [FiniteDimensional Bit V] [FiniteDimensional Bit Y] in
theorem kernel_union (M S : Finset B) :
    fixed f (M ∪ S) = fixed f M ⊓ fixed f S := by
  ext v
  simp [mem_fixed,or_imp,forall_and]

omit [FiniteDimensional Bit V] [FiniteDimensional Bit Y] in
theorem kernel_size (M S : Finset B) :
    finrank Bit (LinearMap.ker (joint f M S)) = finrank Bit (fixed f (M ∪ S)) := by
  rw [joint,ker_domRestrict,← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype,kernel_union]
  rfl

omit [FiniteDimensional Bit Y] in
theorem chain (M S : Finset B) : dim f (M ∪ S) = dim f M + leftDim f M S := by
  have p : dim f M + finrank Bit (fixed f M) = finrank Bit V :=
    (coord f M).finrank_range_add_finrank_ker
  have u : dim f (M ∪ S) + finrank Bit (fixed f (M ∪ S)) = finrank Bit V :=
    (coord f (M ∪ S)).finrank_range_add_finrank_ker
  have w : leftDim f M S + finrank Bit (LinearMap.ker (joint f M S)) =
      finrank Bit (fixed f M) := (joint f M S).finrank_range_add_finrank_ker
  rw [kernel_size] at w
  omega

omit [FiniteDimensional Bit V] in
theorem dim_le (S : Finset B) : dim f S ≤ finrank Bit Y * S.card := by
  apply le_trans (Submodule.finrank_le (LinearMap.range (coord f S)))
  rw [finrank_pi_fintype]
  simp [mul_comm]

omit [FiniteDimensional Bit V] in
theorem left_le (M S : Finset B) : leftDim f M S ≤ finrank Bit Y * S.card := by
  apply le_trans (Submodule.finrank_le (LinearMap.range (joint f M S)))
  rw [finrank_pi_fintype]
  simp [mul_comm]

theorem chain_loss {M S : Finset B} (hd : Disjoint M S) :
    loss f (M ∪ S) = loss f M + (finrank Bit Y * S.card - leftDim f M S) := by
  unfold loss
  rw [card_union_of_disjoint hd,mul_add,chain]
  have p := dim_le f M
  have q := left_le f M S
  omega

variable [Fintype B]
theorem loss_le (M : Finset B) : loss f M ≤ loss f univ := by
  have h := chain_loss f (M := M) (S := univ \ M) (by
    refine Finset.disjoint_left.mpr ?_
    intro i hi h
    exact (mem_sdiff.mp h).2 hi)
  rw [union_sdiff_of_subset (subset_univ M)] at h
  omega

theorem flat_projection (s : ℕ) :
    ∃ M, s*M.card ≤ loss f univ ∧ ∀ S : Finset B, Disjoint M S → S.Nonempty →
      finrank Bit Y * S.card - leftDim f M S < s*S.card := by
  obtain ⟨M,p,h⟩ := mark_all s (loss_le f)
  refine ⟨M,p,?_⟩
  intro S hd hs
  have e := h S hd hs
  rw [chain_loss f hd] at e
  omega

end Direct.Weak
