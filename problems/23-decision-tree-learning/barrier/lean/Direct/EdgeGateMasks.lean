import Direct.TollPrivate

/-! At a zero leaf the activation set reconstructs the maximal assignment. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- W is the set of tested raw slots, R its ones. The untouched raw
slots may all be set to one at a negative leaf. -/
structure Face (E : Finset (Finset X)) (V W R : Finset X) : Prop where
  inside : W ⊆ V
  answers : R ⊆ W
  safe : ∀ e ∈ E, ¬ e ⊆ R ∪ (V \ W)

structure Profile (E : Finset (Finset X)) (V : Finset X)
    (touch : X → Finset Y) (base : Finset Y) where
  ones : Finset X
  active : Finset Y
  domain : ones ⊆ V
  safe : ∀ e ∈ E, ¬ e ⊆ ones
  hits : active = base ∪ ones.biUnion touch
  maximal : ∀ S, ones ⊆ S → S ⊆ V → (∀ e ∈ E, ¬ e ⊆ S) →
    (∀ i ∈ S, touch i ⊆ active) → S ⊆ ones

variable {E : Finset (Finset X)} {V W R : Finset X} {touch : X → Finset Y}
    {base : Finset Y}

omit [DecidableEq X] in
theorem Profile.touches (p : Profile E V touch base) {i : X} (hi : i ∈ p.ones) :
    touch i ⊆ p.active := by
  rw [p.hits]
  exact fun y hy => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hy⟩)

theorem Profile.restore (p : Profile E V touch base) (f : Face E V W R)
    (a : p.ones ∩ W = R) :
    p.ones = R ∪ (V \ W).filter (fun i => touch i ⊆ p.active) := by
  have r : R ⊆ p.ones := a ▸ inter_subset_left
  have l : p.ones ⊆ R ∪ (V \ W).filter (fun i => touch i ⊆ p.active) := by
    intro i hi
    by_cases m : i ∈ W
    · exact mem_union_left _ (a ▸ mem_inter.mpr ⟨hi,m⟩)
    exact mem_union_right _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨p.domain hi,m⟩,p.touches hi⟩)
  refine Subset.antisymm l (p.maximal _ l ?_ ?_ ?_)
  · exact union_subset (r.trans p.domain)
      ((filter_subset _ _).trans sdiff_subset)
  · intro e he h
    exact f.safe e he (h.trans (union_subset_union (Subset.refl _) (filter_subset _ _)))
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact p.touches (r h)
    exact (mem_filter.mp h).2

theorem Profile.unique {p q : Profile E V touch base} (f : Face E V W R)
    (u : p.ones ∩ W = R) (v : q.ones ∩ W = R) (eq : p.active = q.active) :
    p = q := by
  have e : p.ones = q.ones := by rw [p.restore f u,q.restore f v,eq]
  cases p
  cases q
  cases e
  cases eq
  rfl

theorem count_at_leaf (P : Finset (Profile E V touch base)) (f : Face E V W R)
    (Z : Finset Y) (a : ∀ p ∈ P, p.ones ∩ W = R)
    (b : ∀ p ∈ P, p.active ⊆ Z) : P.card ≤ 2^Z.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn Profile.active
    (fun p hp => mem_powerset.mpr (b p hp)) ?_
  exact fun p hp q hq h => Profile.unique f (a p hp) (a q hq) h

end Direct.GraphGate
