import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Tauto

/-!
# Sections and repairs

A word is its set of high positions. A section is obtained by fixing the
coordinates in C. On comparable control words, either the lower section
is identically zero, the upper section is identically one, or they agree.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

def Flat (f : Finset I → Prop) (C : Finset I) : Prop :=
  ∀ L H, L ⊆ H → H ⊆ C →
    f H ∨ (∀ V, Disjoint V C → ¬ f (L ∪ V)) ∨
      (∀ V, Disjoint V C → (f (L ∪ V) ↔ f (H ∪ V)))

def Prime (f : Finset I → Prop) (P : Finset I) : Prop :=
  f P ∧ ∀ Y, Y ⊆ P → f Y → Y = P

def Repair (f : Finset I → Prop) (P : Finset I) (i : I) (X : Finset I) : Prop :=
  Prime (fun V => f (P.erase i ∪ V)) X

def repaired (f : Finset I → Prop) (P X : Finset I) : Finset I :=
  P.filter fun i => Repair f P i X

theorem mem_repaired : i ∈ repaired f P X ↔ i ∈ P ∧ Repair f P i X :=
  mem_filter

theorem Prime.loss (h : Prime f P) (hi : i ∈ P) : ¬ f (P.erase i) := by
  intro a
  exact (erase_ssubset hi).2 (h.2 _ (erase_subset i P) a).ge

theorem Repair.nonempty (h : Repair f P i X) (p : Prime f P)
    (hi : i ∈ P) : X.Nonempty := by
  by_contra hx
  have e : X = ∅ := not_nonempty_iff_eq_empty.mp hx
  subst X
  exact p.loss hi (by simpa using h.1)

theorem decomposition (P C : Finset I) : (P ∩ C) ∪ (P \ C) = P := by
  ext
  simp
  tauto

theorem above (flat : Flat f C) (p : Prime f P) (ext : Disjoint X C)
    (ctrl : Y ⊆ C) (yes : f ((P ∩ C) ∪ Y ∪ X)) :
    f ((P ∩ C) ∪ Y) ∨ f ((P ∩ C) ∪ X) := by
  rcases flat (P ∩ C) ((P ∩ C) ∪ Y) subset_union_left
    (union_subset inter_subset_right ctrl) with a|b|c
  · exact .inl a
  · exact (b (P \ C) disjoint_sdiff.symm (by rw [decomposition]; exact p.1)).elim
  · exact .inr ((c X ext).mpr yes)

theorem data_shape (d : i ∉ C) :
    P.erase i = (P ∩ C) ∪ (P.erase i \ C) := by
  have h : P.erase i ∩ C = P ∩ C := by
    ext z
    simp only [mem_inter, mem_erase]
    exact ⟨fun a => ⟨a.1.2, a.2⟩, fun a => ⟨⟨by rintro rfl; exact d a.2,a.1⟩,a.2⟩⟩
  conv => lhs; rw [← decomposition (P.erase i) C, h]

theorem ctrl_shape (d : i ∈ C) :
    P.erase i = (P ∩ C).erase i ∪ (P \ C) := by
  ext z
  by_cases e : z = i
  · simp [e,d]
  · simp [e]; tauto

theorem no_data (inc : Monotone f) (p : Prime f P) (d : i ∈ P \ C) :
    ¬ f (P ∩ C) := by
  refine fun a => p.loss (mem_sdiff.mp d).1 (inc ?_ a)
  intro z hz
  obtain ⟨l,r⟩ := mem_inter.mp hz
  exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp d).2 r, l⟩

/-- Removing a control from a mixed prime makes the result negative on all data. -/
theorem below (inc : Monotone f) (flat : Flat f C) (p : Prime f P)
    (d : i ∈ P \ C) (a : j ∈ P ∩ C) (h : Disjoint X C) :
    ¬f (P.erase j ∪ X) := by
  obtain ⟨l,r⟩ := mem_inter.mp a
  rw [ctrl_shape r, union_assoc]
  rcases flat ((P ∩ C).erase j) (P ∩ C) (erase_subset _ _) inter_subset_right with w|b|e
  · exact (no_data inc p d w).elim
  · exact b _ (disjoint_union_left.mpr ⟨disjoint_sdiff.symm,h⟩)
  · apply False.elim
    apply p.loss l
    rw [ctrl_shape r]
    apply (e _ disjoint_sdiff.symm).mpr
    rw [decomposition]; exact p.1

/-- On removing a data bit, the unknown repair function is a disjoint OR. -/
theorem either_side (flat : Flat f C) (p : Prime f P)
    (d : i ∉ C) (yes : f (P.erase i ∪ X)) :
    f ((P ∩ C) ∪ (X ∩ C)) ∨ f (P.erase i ∪ (X \ C)) := by
  have go : f ((P ∩ C) ∪ (X ∩ C) ∪ ((P.erase i \ C) ∪ (X \ C))) := by
    rw [← union_assoc, union_right_comm (P ∩ C), ← data_shape d,
      union_assoc, decomposition]
    exact yes
  have dn : Disjoint ((P.erase i \ C) ∪ (X \ C)) C :=
    disjoint_union_left.mpr ⟨disjoint_sdiff.symm,disjoint_sdiff.symm⟩
  rcases above flat p dn inter_subset_right go with a|b
  · exact .inl a
  · rw [← union_assoc, ← data_shape d] at b
    exact .inr b

end Direct.Address
