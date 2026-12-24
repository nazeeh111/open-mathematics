import Direct.CrownExclude

/-! Every pivotal pair in a cell comes from a pivotal pair surviving from the parent. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

open Direct.Compare

variable {I : Type} [DecidableEq I] [Fintype I] {f : Labels I}
    {A X P N : Finset I} {L R : ListOf I}

def pivotalPairs (L R : ListOf I) :=
  (L ×ˢ R).filter (fun q => (q.1 ∩ q.2).card = 1)

def separates (f : Labels I) (L R : ListOf I) (A : Finset I) :=
  ∀ q ∈ pivotalPairs L R, Disjoint (q.1 ∩ q.2) A → coversPair f q.1 q.2 A

def survivors (f : Labels I) (L R : ListOf I) (A X : Finset I) :=
  (pivotalPairs L R).filter (fun q =>
    projects f true A X q.1 ∧ projects f false A X q.2)

theorem no_joint_pin (p : projects f true A X P) (q : projects f false A X N) :
    Disjoint (P ∩ N) A := by
  apply disjoint_left.mpr
  intro i both a
  have t := mem_inter.mp both
  have pos : i ∈ X := p.1 (mem_inter.mpr ⟨t.1,a⟩)
  have neg : i ∈ A \ X := q.1 (mem_inter.mpr ⟨t.2,a⟩)
  exact (mem_sdiff.mp neg).2 pos

theorem shared_bit (p : projects f true A X P) (q : projects f false A X N) :
    (P \ A) ∩ (N \ A) = P ∩ N := by
  ext i
  have no : i ∈ P ∩ N → i ∉ A := fun hh => disjoint_left.mp (no_joint_pin p q) hh
  simp only [mem_inter,mem_sdiff] at *
  exact ⟨fun t => ⟨t.1.1,t.2.1⟩,fun t => ⟨⟨t.1,no t⟩,⟨t.2,no t⟩⟩⟩

theorem enough_survivors (f : Labels I) (L R : ListOf I) (A X : Finset I) :
    (pivotalPairs (sent f L true A X) (sent f R false A X)).card ≤
      (survivors f L R A X).card := by
  let project : Finset I × Finset I → Finset I × Finset I :=
    fun q => (q.1 \ A, q.2 \ A)
  apply le_trans _ (card_image_le (f := project) (s := survivors f L R A X))
  apply card_le_card
  rintro ⟨Y,Z⟩ h
  obtain ⟨terms,pivot⟩ := mem_filter.mp h
  obtain ⟨P,p,yes,hp⟩ := projected_member.mp (mem_product.mp terms).1
  obtain ⟨N,q,no,hq⟩ := projected_member.mp (mem_product.mp terms).2
  change P \ A = Y at hp
  change N \ A = Z at hq
  subst Y Z
  refine mem_image.mpr ⟨(P,N),?_,rfl⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,?_⟩,yes,no⟩
  exact (congrArg Finset.card (shared_bit yes no)).symm.trans pivot

end Direct.Crown
