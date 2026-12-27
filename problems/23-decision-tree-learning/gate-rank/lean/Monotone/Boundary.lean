import Monotone.Slot

/-! A connected set is enlarged using a minimum of the marked
boundary cost. The inequalities hold on all sets, including
disconnected intersections. No assumptions on the adjacency lists
are needed for the counting statements. -/

namespace CubeTree.Boundary
open Finset
variable {V : Type} [DecidableEq V]

def expand (adj : V → Finset V) (A : Finset V) :=
  A ∪ A.biUnion adj

def border (adj : V → Finset V) (A : Finset V) :=
  expand adj A \ A

def fee (adj : V → Finset V) (T A : Finset V) :=
  (border adj A).card + (A ∩ T).card

theorem mem {adj : V → Finset V} {x : V} {A : Finset V} :
    x ∈ expand adj A ↔ x ∈ A ∨ ∃ i ∈ A, x ∈ adj i := by
  simp only [expand, mem_union, mem_biUnion]

theorem grow {adj : V → Finset V} {A B : Finset V} (sub : A ⊆ B) :
    expand adj A ⊆ expand adj B := by
  intro x hx
  rcases mem.mp hx with h | ⟨j,hj,e⟩
  · exact mem.mpr (.inl (sub h))
  · exact mem.mpr (.inr ⟨j,sub hj,e⟩)

theorem closed_union (adj : V → Finset V) (A B : Finset V) :
    expand adj (A ∪ B) = expand adj A ∪ expand adj B := by
  ext x
  simp only [mem_union, mem]
  constructor
  · rintro ((h|h)|⟨i,h,e⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · rcases h with h|h
      · exact .inl (.inr ⟨i,h,e⟩)
      · exact .inr (.inr ⟨i,h,e⟩)
  · rintro ((h|⟨i,h,e⟩)|(h|⟨i,h,e⟩))
    · exact .inl (.inl h)
    · exact .inr ⟨i,.inl h,e⟩
    · exact .inl (.inr h)
    · exact .inr ⟨i,.inr h,e⟩

theorem border_size (adj : V → Finset V) (A : Finset V) :
    (border adj A).card + A.card = (expand adj A).card := by
  exact card_sdiff_add_card_eq_card (show A ⊆ expand adj A from subset_union_left)

theorem submodular (adj : V → Finset V) (T A B : Finset V) :
    fee adj T (A ∪ B) + fee adj T (A ∩ B) ≤ fee adj T A + fee adj T B := by
  have sub : expand adj (A ∩ B) ⊆ expand adj A ∩ expand adj B :=
    subset_inter (grow inter_subset_left) (grow inter_subset_right)
  have h := card_le_card sub
  have e := card_union_add_card_inter (expand adj A) (expand adj B)
  rw [← closed_union] at e
  have s := card_union_add_card_inter A B
  have t := card_union_add_card_inter (A ∩ T) (B ∩ T)
  have k : (A ∩ T) ∪ (B ∩ T) = (A ∪ B) ∩ T := by
    ext x
    simp only [mem_union, mem_inter]
    exact or_and_right.symm
  have l : (A ∩ T) ∩ (B ∩ T) = (A ∩ B) ∩ T := by
    ext x
    simp only [mem_inter]
    exact ⟨fun z => ⟨⟨z.1.1,z.2.1⟩,z.1.2⟩,
      fun z => ⟨⟨z.1.1,z.2⟩,z.1.2,z.2⟩⟩
  rw [k,l] at t
  have a := border_size adj A
  have b := border_size adj B
  have c := border_size adj (A ∪ B)
  have d := border_size adj (A ∩ B)
  unfold fee
  omega

theorem dominate {adj : V → Finset V} {T Z A Q : Finset V}
    (root : Z ⊆ A) (inc : Z ⊆ Q)
    (opt : ∀ X, Z ⊆ X → fee adj T Q ≤ fee adj T X) :
    fee adj T (A ∪ Q) ≤ fee adj T A ∧
    (border adj (A ∪ Q)).card ≤ (border adj A).card := by
  have h := submodular adj T A Q
  have e := opt (A ∩ Q) (subset_inter root inc)
  have le : fee adj T (A ∪ Q) ≤ fee adj T A := by omega
  refine ⟨le, ?_⟩
  have add : A ∩ T ⊆ (A ∪ Q) ∩ T :=
    subset_inter (Subset.trans inter_subset_left subset_union_left) inter_subset_right
  have k := card_le_card add
  unfold fee at le
  omega

theorem extra {adj : V → Finset V} {T A D : Finset V} {b : ℕ}
    (sub : A ⊆ D) (budget : (border adj A).card ≤ b)
    (cost : fee adj T D ≤ fee adj T A) :
    ((D \ A) ∩ T).card ≤ b := by
  have inside : A ∩ T ⊆ D ∩ T :=
    subset_inter (Subset.trans inter_subset_left sub) inter_subset_right
  have e : (D \ A) ∩ T = (D ∩ T) \ (A ∩ T) := by
    ext x
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun ha => h.1.2 ha.1⟩,
      fun h => ⟨⟨h.1.1,fun ha => h.2 ⟨ha,h.1.2⟩⟩,h.1.2⟩⟩
  rw [e]
  have := card_sdiff_add_card_eq_card inside
  unfold fee at cost
  omega

theorem spent {adj : V → Finset V} {X A Q : Finset V} (inc : A ⊆ Q)
    (sep : border adj A ⊆ X) :
    (X \ (Q ∪ border adj Q)).card + (border adj A).card ≤ X.card := by
  have hit : border adj A ⊆ Q ∪ border adj Q := by
    intro v hv
    by_cases h : v ∈ Q
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨grow inc (mem_sdiff.mp hv).1,h⟩)
  have bound := card_sdiff_add_card_eq_card sep
  have sub : X \ (Q ∪ border adj Q) ⊆ X \ border adj A := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨a, fun c => b (hit c)⟩
  exact (Nat.add_le_add_right (card_le_card sub) _).trans bound.le

end CubeTree.Boundary
