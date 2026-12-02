import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Group.Indicator

namespace IrvingLeather.PairWiring

variable {α : Type*} [Fintype α]

/-- Every permutation of the two-leaf blocks admits a block bijection such
that each matched pair of blocks is joined by an original wire. -/
theorem matching (p : (α × Fin 2) ≃ (α × Fin 2)) :
    ∃ u : α ≃ α, ∀ a, ∃ b : Fin 2, (p (a,b)).1 = u a := by
  classical
  let nbr := fun a : α => (Finset.univ : Finset (Fin 2)).image (fun b => (p (a,b)).1)
  have hall (s : Finset α) : s.card ≤ (s.biUnion nbr).card := by
    let bits := (Finset.univ : Finset (Fin 2))
    have incl : (s ×ˢ bits).map p.toEmbedding ⊆ s.biUnion nbr ×ˢ bits := by
      intro z hz
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_map.mp hz
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_biUnion.mpr ⟨a, (Finset.mem_product.mp hab).1, ?_⟩, Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    have bound := Finset.card_le_card incl
    simp [Finset.card_product, bits] at bound
    omega
  obtain ⟨u, hu, huNbr⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  refine ⟨Equiv.ofBijective u ⟨hu, Finite.injective_iff_surjective.mp hu⟩, ?_⟩
  intro a
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (huNbr a)
  exact ⟨b, hb⟩

/-- Feasible expanded terms for any wiring are all retained by some
pair-respecting wiring. The chosen wiring works for every collection of
demands and all nonnegative term weights. -/
theorem domination {W : Type*} [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W]
    (p : (α × Fin 2) ≃ (α × Fin 2)) :
    ∃ u : α ≃ α, ∀ {ι : Type} [Fintype ι] (red blue : ι → Set α)
      (weight : ι → W), (∀ i, 0 ≤ weight i) →
      (∑ i, Set.indicator {j | ∀ a ∈ red j, ∀ b : Fin 2, (p (a,b)).1 ∉ blue j} weight i) ≤
      ∑ i, Set.indicator {j | ∀ a ∈ red j, u a ∉ blue j} weight i := by
  classical
  obtain ⟨u, hu⟩ := matching p
  refine ⟨u, ?_⟩
  intro ι _ red blue weight hw
  apply Finset.sum_le_sum
  intro i _
  have keep : (∀ a ∈ red i, ∀ b : Fin 2, (p (a,b)).1 ∉ blue i) →
      ∀ a ∈ red i, u a ∉ blue i := by
    intro h a ha
    obtain ⟨b, hb⟩ := hu a
    rw [← hb]
    exact h a ha b
  simp only [Set.indicator, Set.mem_setOf_eq]
  split_ifs with hp hq hq
  · exact le_rfl
  · exact False.elim (hq (keep hp))
  · exact hw i
  · exact le_rfl

#print axioms matching
#print axioms domination

end IrvingLeather.PairWiring
