import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-! How a missed set of positions forces two opposite restrictions on the
same free data. The exterior word is common before the two further pins. -/
namespace CubeTree.Orient
open Finset
variable {I : Type} [DecidableEq I]

def Both (f : Finset I → Prop) (J W : Finset I) (L R : Finset I → Prop) : Prop :=
  Disjoint J W ∧ ∃ a b : Finset I, Disjoint a W ∧ Disjoint b W ∧
    a ∩ J ≠ b ∩ J ∧
    (∀ X ⊆ W, f (a ∪ X) ↔ L X) ∧ (∀ X ⊆ W, f (b ∪ X) ↔ R X)

/-- If every extension has to meet U, it must meet the retained part W
    whenever the two opposing words on U outside W exhibit a forbidden pair. -/
theorem hit {f : Finset I → Prop} {J U W a b p : Finset I}
    {L R : Finset I → Prop}
    (sub : W ⊆ U) (outside : Disjoint p U)
    (left : Disjoint a W) (right : Disjoint b W)
    (split : ∀ i ∈ U, i ∉ W → (i ∈ a ↔ i ∉ b))
    (lo : ∀ X ⊆ W, f (p ∪ a ∪ X) ↔ L X)
    (hi : ∀ X ⊆ W, f (p ∪ b ∪ X) ↔ R X)
    (meets : ¬ Disjoint J U) (avoid : ¬ Both f J W L R) :
    ¬ Disjoint J W := by
  intro miss
  refine avoid ⟨miss,p ∪ a,p ∪ b,disjoint_union_left.mpr ⟨outside.mono_right sub,left⟩,
    disjoint_union_left.mpr ⟨outside.mono_right sub,right⟩,?_,lo,hi⟩
  intro e
  apply meets
  refine disjoint_left.mpr ?_
  intro i ij iu
  have ip : i ∉ p := disjoint_left.mp outside.symm iu
  have m : i ∈ (p ∪ a) ∩ J ↔ i ∈ (p ∪ b) ∩ J := by rw [e]
  have eq' : i ∈ a ↔ i ∈ b := by simpa [ij,ip] using m
  have opp := split i iu (disjoint_left.mp miss ij)
  by_cases ha : i ∈ a
  · exact opp.mp ha (eq'.mp ha)
  · exact ha (opp.mpr (fun hb => ha (eq'.mpr hb)))

def center (i : I) (Y X : Finset I) :=
  (i ∈ X ∧ (Y ∩ X).Nonempty) ∨ Y ⊆ X

/-- Omitted rim positions all low. -/
theorem lowRim {i : I} {Y V X : Finset I} (off : i ∉ Y) (inc : V ⊆ Y)
    (rest : (Y \ V).Nonempty) (word : X ⊆ insert i V) :
    center i Y X ↔ i ∈ X ∧ (V ∩ X).Nonempty := by
  have small : ∀ j ∈ Y, j ∈ X → j ∈ V := by
    intro j jy jx
    exact (mem_insert.mp (word jx)).resolve_left (fun h => off (h ▸ jy))
  constructor
  · rintro (⟨ix,j,h⟩ | all)
    · have m := mem_inter.mp h
      exact ⟨ix,j,mem_inter.mpr ⟨small j m.1 m.2,m.2⟩⟩
    · obtain ⟨j,h⟩ := rest
      have m := mem_sdiff.mp h
      exact False.elim (m.2 (small j m.1 (all m.1)))
  · rintro ⟨ix,j,h⟩
    have m := mem_inter.mp h
    exact Or.inl ⟨ix,j,mem_inter.mpr ⟨inc m.1,m.2⟩⟩

/-- Omitted rim positions all high. -/
theorem highRim {i : I} {Y V X : Finset I} (off : i ∉ Y) (inc : V ⊆ Y)
    (rest : (Y \ V).Nonempty) :
    center i Y ((Y \ V) ∪ X) ↔ i ∈ X ∨ V ⊆ X := by
  constructor
  · rintro (⟨h,_⟩ | all)
    · exact Or.inl ((mem_union.mp h).resolve_left (fun m => off (mem_sdiff.mp m).1))
    · right
      intro j jv
      exact (mem_union.mp (all (inc jv))).resolve_left
        (fun m => (mem_sdiff.mp m).2 jv)
  · rintro (ix | all)
    · obtain ⟨j,jr⟩ := rest
      exact Or.inl ⟨mem_union_right _ ix,j,
        mem_inter.mpr ⟨(mem_sdiff.mp jr).1,mem_union_left _ jr⟩⟩
    · right
      intro j jy
      by_cases h : j ∈ V
      · exact mem_union_right _ (all h)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨jy,h⟩)

end CubeTree.Orient
