import Direct.AddressPacking

/-!
# At least one of two pools consists of controls
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

/-- When a positive prime uses data, a recorded control repair works for
every data position of that prime. The learner does not know the split. -/
theorem shared (inc : Monotone f) (flat : Flat f C) (top : f C) (scope : C ⊆ U)
    (p : Prime f P) (hi : i ∈ P \ C) :
    ∃ X ∈ records f U P, X ⊆ C ∧ P \ C ⊆ repaired f P X := by
  let g := fun Z => f (P.erase i ∪ Z)
  have mon : Monotone g := fun _ _ h => inc (union_subset_union Subset.rfl h)
  have neg : ¬ g ∅ := by
    simpa [g] using p.loss (mem_sdiff.mp hi).1
  have allowed : C \ P ⊆ U \ P := fun _ h =>
    mem_sdiff.mpr ⟨scope (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have pos : g (C \ P) := by
    apply (controller_response inc flat p hi sdiff_subset).mpr
    rw [inter_comm,decomposition]
    exact top
  obtain ⟨X,hx,must⟩ := pack_hits mon neg
    (card_le_card (sdiff_subset : U \ P ⊆ U)) allowed pos
  have a : X ∈ records f U P := mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hx⟩
  obtain ⟨_,h⟩ := pack_member hx
  rcases classify inc flat p hi h with l|r
  · exact ⟨X,a,l⟩
  · exact (must (Disjoint.mono_right sdiff_subset r.1)).elim

def Best (f : Finset I → Prop) (U P X : Finset I) : Prop :=
  X ∈ records f U P ∧ ∀ Y ∈ records f U P,
    (repaired f P Y).card ≤ (repaired f P X).card

theorem best_exists (h : (records f U P).Nonempty) : ∃ X, Best f U P X := by
  exact exists_max_image _ (fun Y => (repaired f P Y).card) h

/-- The second pool can be restricted to the prime unless every
deletion has the same minimal repair. -/
def second (f : Finset I → Prop) (P X : Finset I) : Finset I :=
  if repaired f P X = P then X else P \ repaired f P X

theorem dichotomy (inc : Monotone f) (flat : Flat f C) (top : f C)
    (bottom : ∀ Y, Disjoint Y C → ¬ f Y) (scope : C ⊆ U)
    (p : Prime f P) (best : Best f U P X) :
    repaired f P X ⊆ C ∨ second f P X ⊆ C := by
  by_cases a : repaired f P X ⊆ C
  · exact .inl a
  apply Or.inr
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr a
  obtain ⟨r,d⟩ := mem_sdiff.mp hi
  obtain ⟨ip,hit⟩ := mem_repaired.mp r
  have q : i ∈ P \ C := mem_sdiff.mpr ⟨ip,d⟩
  obtain ⟨Y,hy,_,cover⟩ := shared inc flat top scope p q
  have bound := (card_le_card cover).trans (best.2 Y hy)
  have remaining : P \ C ⊆ repaired f P X ∧
      (repaired f P X = P → X ⊆ C) := by
    rcases classify inc flat p q hit with u|v
    · exact ⟨u.2,fun _ => u.1⟩
    · have e := eq_of_subset_of_card_le v.2 bound
      refine ⟨e.ge,fun all => ?_⟩
      have sep : Disjoint P C := by
        conv => lhs; rw [← all,e]
        exact disjoint_sdiff.symm
      exact (bottom _ sep p.1).elim
  unfold second
  split
  · exact remaining.2 ‹_›
  · intro j hj
    obtain ⟨jp,jn⟩ := mem_sdiff.mp hj
    by_contra jn'
    exact jn (remaining.1 (mem_sdiff.mpr ⟨jp,jn'⟩))

end Direct.Address
