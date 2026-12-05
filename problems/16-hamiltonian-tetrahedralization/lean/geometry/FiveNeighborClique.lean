import Mathlib.Data.Finset.Powerset

namespace FiveNeighborClique

/-- All distinct tetrahedra supported on at most five labels share a triangle. -/
theorem share_triangle {α : Type*} [DecidableEq α] {labels a b : Finset α}
    (five : labels.card ≤ 5) (ha : a ⊆ labels) (hb : b ⊆ labels)
    (ca : a.card = 4) (cb : b.card = 4) (ne : a ≠ b) : (a ∩ b).card = 3 := by
  have bound := Finset.card_le_card (Finset.union_subset ha hb)
  have sum := Finset.card_union_add_card_inter a b
  have le := Finset.card_le_card (Finset.inter_subset_left : a ∩ b ⊆ a)
  have small : (a ∩ b).card ≠ 4 := by
    intro equal
    have ea := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : a ∩ b ⊆ a)
      (by omega)
    have eb := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : a ∩ b ⊆ b)
      (by omega)
    exact ne (ea.symm.trans eb)
  omega

/-- A tetrahedron with a clique neighbor has at most three triangular
ports that the neighbor does not also own. -/
theorem port_capacity {α : Type*} [DecidableEq α] {labels a b : Finset α}
    (five : labels.card ≤ 5) (ha : a ⊆ labels) (hb : b ⊆ labels)
    (ca : a.card = 4) (cb : b.card = 4) (ne : a ≠ b)
    (ports : Finset (Finset α)) (owners : ∀ f ∈ ports, f ⊆ a ∧ f.card=3 ∧ ¬ f ⊆ b) :
    ports.card ≤ 3 := by
  have shared : a ∩ b ∈ a.powersetCard 3 := Finset.mem_powersetCard.mpr
    ⟨Finset.inter_subset_left,share_triangle five ha hb ca cb ne⟩
  have sub : ports ⊆ (a.powersetCard 3).erase (a ∩ b) := by
    intro f hf
    obtain ⟨sub,card,out⟩ := owners _ hf
    exact Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ Finset.inter_subset_right),
      Finset.mem_powersetCard.mpr ⟨sub,card⟩⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem shared,Finset.card_powersetCard,ca] at h
  exact h

/-- Four distinct surviving exterior ports cannot all have the same owner
in a clique with at least two tetrahedra. This provides the size hypothesis
for the two-interval routing lemma. -/
theorem four_ports_supply_two_owners {α : Type*} [DecidableEq α] {labels : Finset α}
    (five : labels.card ≤ 5) (cells ports : Finset (Finset α))
    (tet : ∀ c ∈ cells, c ⊆ labels ∧ c.card=4) (two : 2 ≤ cells.card)
    (four : 4 ≤ ports.card) (owner : Finset α → Finset α)
    (valid : ∀ f ∈ ports, owner f ∈ cells ∧ f.card=3 ∧ f ⊆ owner f ∧
      ∀ c ∈ cells, c ≠ owner f → ¬ f ⊆ c) : 2 ≤ (ports.image owner).card := by
  classical
  by_contra low
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < ports.card by omega)
  let a := owner f
  have ha : a ∈ cells := (valid f hf).1
  have eq : {a} = ports.image owner := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hf))
    (by simp; omega)
  have allSame (g) (hg : g ∈ ports) : owner g = a := by
    have mem := Finset.mem_image_of_mem owner hg
    rw [← eq] at mem
    exact Finset.mem_singleton.mp mem
  have other : ∃ b ∈ cells, b ≠ a := by
    by_contra none
    have only : cells ⊆ {a} := fun b hb => Finset.mem_singleton.mpr
      (not_ne_iff.mp (fun diff => none ⟨b,hb,diff⟩))
    have bound := Finset.card_le_card only
    simp at bound
    omega
  obtain ⟨b,hb,diff⟩ := other
  obtain ⟨sa,ca⟩ := tet a ha
  obtain ⟨sb,cb⟩ := tet b hb
  have limited := port_capacity five sa sb ca cb diff.symm ports (fun g hg => by
    obtain ⟨_,card,sub,unique⟩ := valid g hg
    rw [allSame g hg] at sub unique
    exact ⟨sub,card,unique b hb diff⟩)
  omega

/-- Select a different owner for each of two intervals if at least two
owners survive in total and neither interval loses both its contacts. -/
theorem distinct_owners {β : Type*} [DecidableEq β] {left right : Finset β}
    (hl : left.Nonempty) (hr : right.Nonempty) (many : 2 ≤ (left ∪ right).card) :
    ∃ a ∈ left, ∃ b ∈ right, a ≠ b := by
  classical
  by_contra h
  have eq : ∀ a ∈ left, ∀ b ∈ right, a=b := by
    intro a ha b hb
    by_contra ne
    exact h ⟨a,ha,b,hb,ne⟩
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  have sub : left ∪ right ⊆ {x} := by
    intro z hz
    apply Finset.mem_singleton.mpr
    rcases Finset.mem_union.mp hz with l | r
    · exact (eq z l y hy).trans (eq x hx y hy).symm
    · exact (eq x hx z r).symm
  have lim := Finset.card_le_card sub
  simp at lim
  omega

/-- Traverse the clique between the owners just selected. The list contains
every cell once, begins and ends at the designated pair and, more strongly,
all its distinct positions have three common labels. -/
theorem two_interval_route {α : Type*} [DecidableEq α] {labels : Finset α}
    (five : labels.card ≤ 5) (cells left right : Finset (Finset α))
    (tet : ∀ c ∈ cells, c ⊆ labels ∧ c.card=4)
    (inLeft : left ⊆ cells) (inRight : right ⊆ cells)
    (hl : left.Nonempty) (hr : right.Nonempty) (many : 2 ≤ (left ∪ right).card) :
    ∃ a ∈ left, ∃ b ∈ right, ∃ mid : List (Finset α),
      let path := a :: (mid ++ [b])
      path.Nodup ∧ (∀ c, c ∈ path ↔ c ∈ cells) ∧ path.Pairwise (fun x y => (x ∩ y).card = 3) := by
  obtain ⟨a,ha,b,hb,ne⟩ := distinct_owners hl hr many
  let mid := ((cells.erase a).erase b).toList
  let path := a :: (mid ++ [b])
  have hmid (c : Finset α) : c ∈ mid ↔ c ≠ b ∧ c ≠ a ∧ c ∈ cells := by
    simp [mid]
  have nd : path.Nodup := by
    change (a :: (mid ++ [b])).Nodup
    simp [List.nodup_cons,List.nodup_append,ne,hmid,mid,Finset.nodup_toList]
  have seen (c : Finset α) : c ∈ path ↔ c ∈ cells := by
    change c ∈ a :: (mid ++ [b]) ↔ _
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,hmid]
    by_cases ea : c=a
    · simpa [ea] using inLeft ha
    by_cases eb : c=b
    · simpa [eb] using inRight hb
    simp [ea,eb]
  refine ⟨a,ha,b,hb,mid,nd,seen,?_⟩
  apply nd.imp_of_mem
  intro x y hx hy nexy
  obtain ⟨sx,cx⟩ := tet x ((seen x).mp hx)
  obtain ⟨sy,cy⟩ := tet y ((seen y).mp hy)
  exact share_triangle five sx sy cx cy nexy

#print axioms share_triangle
#print axioms port_capacity
#print axioms four_ports_supply_two_owners
#print axioms distinct_owners
#print axioms two_interval_route
end FiveNeighborClique
