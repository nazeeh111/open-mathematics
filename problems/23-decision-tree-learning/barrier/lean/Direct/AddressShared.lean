import Direct.AddressRule

/-!
# A common repair for the data positions
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

theorem core_subset (P C : Finset I) (d : i ∉ C) : P ∩ C ⊆ P.erase i := by
  intro z hz
  obtain ⟨l,r⟩ := mem_inter.mp hz
  exact mem_erase.mpr ⟨by rintro rfl; exact d r,l⟩

theorem controller_response (inc : Monotone f) (flat : Flat f C) (p : Prime f P)
    (d : i ∈ P \ C) (sub : X ⊆ C) :
    f (P.erase i ∪ X) ↔ f ((P ∩ C) ∪ X) := by
  obtain ⟨l,r⟩ := mem_sdiff.mp d
  have eq : X ∩ C = X := inter_eq_left.mpr sub
  have empty : X \ C = ∅ := sdiff_eq_empty_iff_subset.mpr sub
  refine ⟨fun a => ?_, inc (union_subset_union (core_subset _ _ r) Subset.rfl)⟩
  rcases either_side flat p r a with h|h
  · rwa [eq] at h
  · rw [empty,union_empty] at h
    exact (p.loss l h).elim

theorem common (inc : Monotone f) (flat : Flat f C) (p : Prime f P)
    (d : i ∈ P \ C) (sub : X ⊆ C) (hit : Repair f P i X) :
    P \ C ⊆ repaired f P X := by
  intro j hj
  refine mem_repaired.mpr ⟨(mem_sdiff.mp hj).1,?_,?_⟩
  · exact (controller_response inc flat p hj sub).mpr
      ((controller_response inc flat p d sub).mp hit.1)
  · intro Y y h
    have q := y.trans sub
    exact hit.2 _ y ((controller_response inc flat p d q).mpr
      ((controller_response inc flat p hj q).mp h))

/-- Every recorded repair that helps a data position is on one side.
The direction of containment is reversed between the two cases. -/
theorem classify (inc : Monotone f) (flat : Flat f C) (p : Prime f P)
    (d : i ∈ P \ C) (hit : Repair f P i X) :
    (X ⊆ C ∧ P \ C ⊆ repaired f P X) ∨
    (Disjoint X C ∧ repaired f P X ⊆ P \ C) := by
  have di := (mem_sdiff.mp d).2
  rcases either_side flat p di hit.1 with h|h
  · have e := hit.2 (X ∩ C) inter_subset_left
      (inc (union_subset_union (core_subset P C di) Subset.rfl) h)
    have a : X ⊆ C := by
      conv => lhs; rw [← e]
      exact inter_subset_right
    exact .inl ⟨a, common inc flat p d a hit⟩
  · have e : X \ C = X := hit.2 _ sdiff_subset h
    have n : Disjoint X C := by
      conv => lhs; rw [← e]
      exact disjoint_sdiff.symm
    refine .inr ⟨n,?_⟩
    intro j hj
    obtain ⟨l,r⟩ := mem_repaired.mp hj
    exact mem_sdiff.mpr ⟨l,fun v => below inc flat p d (mem_inter.mpr ⟨l,v⟩) n r.1⟩

end Direct.Address
