import Direct.CrownInit

/-! Choosing a common forced coordinate by one minimum row, without finding an unknown module. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {R J U : Finset I}

/-- An empty minimum row forces its index. A nonempty minimum row forces each
of its entries, simultaneously for every pair of hidden sets. -/
theorem minimum_row {m : I} {r : I → Finset I} (mr : m ∈ R)
    (small : ∀ i ∈ R, (r m).card ≤ (r i).card)
    (rows : (R ∩ U).Nonempty) (cols : (J ∩ U).Nonempty)
    (inside : ∀ i ∈ R, i ∈ U → r i ⊆ J ∩ U)
    (outside : ∀ i ∈ R, i ∉ U → J ∩ U ⊆ r i) :
    r m ⊆ U ∧ (r m = ∅ → m ∈ U) := by
  by_cases h : m ∈ U
  · exact ⟨(inside m mr h).trans inter_subset_right,fun _ => h⟩
  obtain ⟨j,hj⟩ := rows
  have p := mem_inter.mp hj
  have le := (small j p.1).trans (card_le_card (inside j p.1 p.2))
  have eq := eq_of_subset_of_card_le (outside m mr h) le
  rw [← eq]
  exact ⟨inter_subset_right,fun e => (cols.ne_empty e).elim⟩

theorem common_pick {r : I → Finset I} (non : R.Nonempty) (within : ∀ i ∈ R, r i ⊆ J) :
    ∃ k ∈ R ∪ J, ∀ M, (R ∩ M).Nonempty → (J ∩ M).Nonempty →
      (∀ i ∈ R, i ∈ M → r i ⊆ J ∩ M) →
      (∀ i ∈ R, i ∉ M → J ∩ M ⊆ r i) → k ∈ M := by
  obtain ⟨m,hm,least⟩ := Finset.exists_min_image R (fun i => (r i).card) non
  by_cases h : (r m).Nonempty
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,mem_union_right _ (within m hm hj),?_⟩
    intro M row col p q
    exact (minimum_row hm least row col p q).1 hj
  refine ⟨m,mem_union_left _ hm,?_⟩
  intro M row col p q
  exact (minimum_row hm least row col p q).2 (not_nonempty_iff_eq_empty.mp h)

end Direct.Crown
