import Direct.BudgetTree

/-! Choosing disjoint traces in the children of a prime node. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {X I K : Type}
    {N : Finset X} {C : K → Finset X} {B : I → Finset X}

/-- In a prime node a proper trace lying wholly inside it cannot
contain every child it meets. -/
def Proper (N : Finset X) (C : K → Finset X) (S : Finset X) : Prop :=
  S ⊆ N ∧ S ≠ N ∧ S.Nonempty ∧
  (∀ k, (∃ x ∈ C k, x ∈ S) → (S ⊆ C k ∨ C k ⊆ S)) ∧
  ((∀ k, (∃ x ∈ C k, x ∈ S) → C k ⊆ S) → ∃ k, S = C k)

theorem in_one_child {S : Finset X} (p : Proper N C S)
    : ∃ k, S ⊆ C k := by
  by_cases h : ∀ k, (∃ x ∈ C k, x ∈ S) → C k ⊆ S
  · obtain ⟨k,e⟩ := p.2.2.2.2 h
    exact ⟨k,e.le⟩
  by_contra none
  apply h
  intro k m
  exact (p.2.2.2.1 k m).resolve_left (fun z => none ⟨k,z⟩)

theorem child_embedding
    (inside : ∀ k, C k ⊆ N)
    (nonempty : ∀ k, (C k).Nonempty)
    (partition : ∀ k l x, x ∈ C k → x ∈ C l → k = l)
    (cover : ∀ x ∈ N, ∃ i, x ∈ B i)
    (proper : ∀ i, (∃ x ∈ N, x ∈ B i) → Proper N C (B i)) :
    ∃ e : K → I, Function.Injective e ∧
      ∀ k, (B (e k)).Nonempty ∧ B (e k) ⊆ C k := by
  have exists_at (k : K) : ∃ i, (B i).Nonempty ∧ B i ⊆ C k := by
    obtain ⟨x,hx⟩ := nonempty k
    have p := inside k hx
    obtain ⟨i,hi⟩ := cover x p
    obtain ⟨l,h⟩ := in_one_child (proper i ⟨x,p,hi⟩)
    have eq := partition k l x hx (h hi)
    exact ⟨i,⟨x,hi⟩,by rwa [eq]⟩
  choose e he using exists_at
  refine ⟨e,?_,he⟩
  intro a b h
  obtain ⟨x,hx⟩ := (he a).1
  exact partition a b x ((he a).2 hx) ((he b).2 (by rwa [← h]))

end Direct.Budget
