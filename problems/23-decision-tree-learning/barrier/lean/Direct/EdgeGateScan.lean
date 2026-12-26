import Direct.EdgeGateMasks

/-! A feasible raw term supplies an unqueried position halving the remaining weight. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {E : Finset (Finset X)} {V R : Finset X}
    {touch : X → Finset Y} {base : Finset Y}

def contrib (a : Profile E V touch base → ℕ) (R : Finset X)
    (p : Profile E V touch base) :=
  if R ⊆ p.ones then 2^(a p) else (0:ℕ)

def weight (C : Finset (Profile E V touch base)) (a : Profile E V touch base → ℕ)
    (R : Finset X) := ∑ p ∈ C, contrib a R p

variable (C : Finset (Profile E V touch base)) (a : Profile E V touch base → ℕ)
    {i j : X}

theorem empty_weight : weight C a ∅ = ∑ p ∈ C, 2^(a p) := by
  simp [weight,contrib]

theorem raw_pair (conflict : ∀ p ∈ C, R ⊆ p.ones → i ∈ p.ones → j ∉ p.ones) :
    weight C a (insert i R) + weight C a (insert j R) ≤ weight C a R := by
  unfold weight
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases h : R ⊆ p.ones
  · by_cases l : i ∈ p.ones
    · simp [contrib,insert_subset_iff,h,l,conflict p hp h l]
    simp [contrib,insert_subset_iff,h,l]
    split <;> simp
  simp [contrib,insert_subset_iff,h]

theorem raw_choice (e : Finset X) (pos : e ∈ E) (possible : ¬ e ⊆ R)
    (small : e.card ≤ 2) : ∃ i ∈ e \ R, 2 * weight C a (insert i R) ≤ weight C a R := by
  have ne : (e \ R).Nonempty := by
    by_contra h
    exact possible (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨i,hi⟩ := ne
  have u : (e \ R).card ≤ 2 := (card_le_card sdiff_subset).trans small
  obtain ⟨j,hj,c⟩ : ∃ j ∈ e \ R, e \ R ⊆ {i,j} := by
    by_cases m : ∃ j ∈ e \ R, j ≠ i
    · obtain ⟨j,hj,ne⟩ := m
      have sub : ({i,j} : Finset X) ⊆ e \ R :=
        insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
      refine ⟨j,hj,?_⟩
      rw [eq_of_subset_of_card_le sub (by simpa [Ne.symm ne] using u)]
    refine ⟨i,hi,?_⟩
    intro j hj
    have eq : j = i := Classical.byContradiction fun h => m ⟨j,hj,h⟩
    simp [eq]
  have bound : weight C a (insert i R) + weight C a (insert j R) ≤ weight C a R := by
    apply raw_pair
    intro p _ h x y
    apply p.safe e pos
    intro t ht
    by_cases b : t ∈ R
    · exact h b
    have := c (mem_sdiff.mpr ⟨ht,b⟩)
    simp only [mem_insert,mem_singleton] at this
    rcases this with rfl|rfl
    · exact x
    exact y
  by_cases l : weight C a (insert i R) ≤ weight C a (insert j R)
  · exact ⟨i,hi,by omega⟩
  exact ⟨j,hj,by omega⟩

end Direct.GraphGate
