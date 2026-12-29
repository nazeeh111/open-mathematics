import Direct.GroupsBoard

/-! Choosing one high position per required row. -/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {R J : Type}

def Meets (s : Finset R) (x : Finset (Cell R J)) : Prop :=
  ∀ i ∈ s, ∃ j : J, (some i, j) ∈ x

theorem selection {s : Finset R} {x : Finset (Cell R J)} (h : Meets s x) :
    ∃ t : Finset (Cell R J), t ⊆ x ∧ t.card ≤ s.card ∧ Meets s t ∧
      ∀ a ∈ t, ∃ i ∈ s, a.1 = some i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp [Meets]⟩
  | @insert i s absent ih =>
    obtain ⟨j,ij⟩ := h i (mem_insert_self _ _)
    obtain ⟨t, tx, cost, hit, inside⟩ :=
      ih (fun a ha => h a (mem_insert_of_mem ha))
    refine ⟨insert (some i,j) t, insert_subset ij tx, ?_, ?_, ?_⟩
    · rw [card_insert_of_not_mem absent]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right cost _)
    · intro a ha
      rcases mem_insert.mp ha with rfl | h'
      · exact ⟨j, mem_insert_self _ _⟩
      · obtain ⟨l, al⟩ := hit a h'
        exact ⟨l, mem_insert_of_mem al⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | h'
      · exact ⟨_, mem_insert_self _ _, rfl⟩
      obtain ⟨a, ha, e⟩ := inside p h'
      exact ⟨a, mem_insert_of_mem ha, e⟩

variable [Fintype R] [Fintype J]

theorem full_row {x : Finset (Cell R J)} (hit : ∀ i, ∃ j, (some i, j) ∈ x)
    (a : R) (full : ∀ j, (some a, j) ∈ x) :
    ∃ s : Finset (Cell R J), s ⊆ x ∧ s.card ≤ Fintype.card R - 1 + Fintype.card J ∧
      (∀ i ∈ s, i.1 ≠ none) ∧ ∀ y, s ⊆ y → rule y := by
  obtain ⟨t, tx, cost, meets, inside⟩ :=
    selection (s := univ.erase a) (x := x) (fun i _ => hit i)
  refine ⟨t ∪ allOf (some a), union_subset tx ?_, ?_, ?_, ?_⟩
  · rintro ⟨b,j⟩ hj
    obtain rfl := mem_allOf.mp hj
    exact full _
  · rw [card_erase_of_mem (mem_univ _), card_univ] at cost
    exact (card_union_le _ _).trans (Nat.add_le_add cost (le_of_eq (size_allOf _)))
  · rintro ⟨b,j⟩ hp
    rcases mem_union.mp hp with q | q
    · obtain ⟨i, _, e⟩ := inside _ q
      rw [e]
      simp
    · obtain rfl := mem_allOf.mp q
      simp
  · intro y sub
    have row (j : J) : (some a,j) ∈ y := sub (mem_union_right _ (by simp))
    refine ⟨?_, some a, row⟩
    intro i
    by_cases e : i = a
    · subst i
      obtain ⟨j,_⟩ := hit a
      exact ⟨j, row j⟩
    obtain ⟨j, ij⟩ := meets i (by simp [e])
    exact ⟨j, sub (mem_union_left _ ij)⟩

end Direct.Groups
