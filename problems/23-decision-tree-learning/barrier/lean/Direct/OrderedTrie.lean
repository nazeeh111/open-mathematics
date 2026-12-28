import Direct.OrderedBoundary

/-!
# Deciding whether the current prefix contains a new minimal yes

The set P of prefix positions can be arbitrary. The local upward
closure is generated from all earlier minimal words. Its maximal
rejections either reveal a new positive or give maximal rejections on
the restricted target. Negative certificates can be reused globally.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Ordered

variable {I : Type} {f : Finset I → Prop} {P A x y : Finset I}

/-- The filtered family uses strict inclusion on the chosen prefix. -/
def Earlier (f : Finset I → Prop) (P A x : Finset I) : Prop :=
  ∃ b, First f b ∧ b ∩ P ⊂ A ∧ b ⊆ x

/-- A maximal rejection in the face whose prefix is A. -/
def Test (f : Finset I → Prop) (P A x : Finset I) : Prop :=
  x ∩ P = A ∧ ¬ Earlier f P A x ∧
    ∀ y, x ⊆ y → y ∩ P = A → ¬ Earlier f P A y → y = x

theorem contained (inc : Monotone f) (h : Earlier f P A x) : f x := by
  obtain ⟨_,hb,_,hx⟩ := h
  exact inc hx hb.1

theorem inherits (h : Earlier f P A x) (xy : x ⊆ y) : Earlier f P A y := by
  obtain ⟨b,hb,lo,hx⟩ := h
  exact ⟨b,hb,lo,hx.trans xy⟩

theorem extend [Fintype I] (pin : x ∩ P = A) (h : ¬ Earlier f P A x) :
    ∃ y, x ⊆ y ∧ Test f P A y := by
  let S := univ.filter fun y : Finset I => x ⊆ y ∧ y ∩ P = A ∧ ¬ Earlier f P A y
  obtain ⟨z,hz,m⟩ := exists_max_image S card
    ⟨x,mem_filter.mpr ⟨mem_univ _,Subset.rfl,pin,h⟩⟩
  obtain ⟨_,le,e,clear⟩ := mem_filter.mp hz
  refine ⟨z,le,e,clear,fun y yl yp yn => (eq_of_subset_of_card_le yl ?_).symm⟩
  exact m _ (mem_filter.mpr ⟨mem_univ _,le.trans yl,yp,yn⟩)

theorem fresh (h : First f x) (pin : x ∩ P = A) : ¬ Earlier f P A x := by
  rintro ⟨b,hb,earlier,le⟩
  have e := h.2 b le hb.1
  exact (Finset.ssubset_iff_subset_ne.mp earlier).2 (e ▸ pin)

theorem newly_found (h : Test f P A x) (yes : f x) :
    ∃ b, First f b ∧ b ∩ P = A ∧ b ⊆ x := by
  obtain ⟨b,le,hb⟩ := first_exists yes
  refine ⟨b,hb,?_,le⟩
  have sub : b ∩ P ⊆ A := by
    rw [← h.1]
    exact inter_subset_inter le Subset.rfl
  by_contra ne
  exact h.2.1 ⟨b,hb,Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩,le⟩

theorem exact_prefix [Fintype I] (inc : Monotone f) (P A : Finset I) :
    (∃ x, Test f P A x ∧ f x) ↔ ∃ b, First f b ∧ b ∩ P = A := by
  constructor
  · rintro ⟨x,h,yes⟩
    obtain ⟨b,hb,pin,_⟩ := newly_found h yes
    exact ⟨b,hb,pin⟩
  · rintro ⟨b,hb,pin⟩
    obtain ⟨x,le,h⟩ := extend pin (fresh hb pin)
    exact ⟨x,h,inc le hb.1⟩

theorem local_last (inc : Monotone f) (h : Test f P A x)
    (le : x ⊆ y) (pin : y ∩ P = A) (no : ¬ f y) : y = x :=
  h.2.2 y le pin (mt (contained inc) no)

/-- Any negative completion of a failed test adds only prefix ones. -/
theorem same_suffix (inc : Monotone f) (h : Test f P A x)
    (le : x ⊆ y) (no : ¬ f y) : y \ P = x \ P := by
  have eq : x ∪ (y \ P) = x := by
    apply local_last inc h subset_union_left
    · have e : (y \ P) ∩ P = ∅ := by
        ext i
        simp
      rw [union_inter_distrib_right,e,union_empty,h.1]
    · intro yes
      exact no (inc (union_subset le sdiff_subset) yes)
  apply Subset.antisymm
  · exact fun i hi => mem_sdiff.mpr ⟨(show i ∈ x from by
      rw [← eq]
      exact mem_union.mpr (Or.inr hi)),(mem_sdiff.mp hi).2⟩
  · exact sdiff_subset_sdiff le Subset.rfl

theorem reuse (inc : Monotone f) (h : Test f P A x) (t : Test f P A y)
    {z : Finset I} (no : ¬ f z) (l : x ⊆ z) (r : y ⊆ z) : x = y := by
  have p : (x ∪ y) ∩ P = A := by rw [union_inter_distrib_right,h.1,t.1,union_idempotent]
  have n : ¬ f (x ∪ y) := fun ok => no (inc (union_subset l r) ok)
  exact (local_last inc h subset_union_left p n).symm.trans
    (local_last inc t subset_union_right p n)

theorem negative_count [Fintype I] (inc : Monotone f) (P A : Finset I) :
    (univ.filter fun x => Test f P A x ∧ ¬ f x).card ≤ (highs f).card := by
  have move (x : Finset I) : ∃ y, ¬ f x → x ⊆ y ∧ Last f y := by
    by_cases h : f x
    · exact ⟨x,fun nh => (nh h).elim⟩
    obtain ⟨y,le,last⟩ := last_exists h
    exact ⟨y,fun _ => ⟨le,last⟩⟩
  choose lift ok using move
  apply card_le_card_of_injOn lift
  · intro x h
    exact mem_filter.mpr ⟨mem_univ _, (ok _ (mem_filter.mp h).2.2).2⟩
  intro x hx y hy e
  obtain ⟨_,tx,nx⟩ := mem_filter.mp hx
  obtain ⟨_,ty,ny⟩ := mem_filter.mp hy
  exact reuse inc tx ty (ok x nx).2.1 (ok x nx).1 (by rw [e]; exact (ok y ny).1)

end Direct.Ordered
