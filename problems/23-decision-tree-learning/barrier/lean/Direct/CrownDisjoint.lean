import Direct.CrownAccount

/-! The sum of all child pair counts is at most the parent count, and a failed test forces the common bit. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

open Direct.Compare

variable {I : Type} [DecidableEq I] [Fintype I] {f : Labels I}
    {A : Finset I} {L R : ListOf I}

theorem separated_pivots (up : Monotone f) (h : separates f L R A) :
    (∑ X ∈ A.powerset, (pivotalPairs (sent f L true A X) (sent f R false A X)).card)
      ≤ (pivotalPairs L R).card := by
  have d : Set.PairwiseDisjoint (A.powerset : Set (Finset I)) (survivors f L R A) := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro q x y
    obtain ⟨p,lx,rx⟩ := mem_filter.mp x
    obtain ⟨_,ly,ry⟩ := mem_filter.mp y
    exact ne (unique_cell up (h q p (no_joint_pin lx rx))
      lx rx ly ry (mem_powerset.mp hx) (mem_powerset.mp hy))
  apply le_trans (sum_le_sum (s := A.powerset) (fun X _ => enough_survivors f L R A X))
  rw [← card_biUnion d]
  apply card_le_card
  intro q hq
  obtain ⟨_,_,m⟩ := mem_biUnion.mp hq
  exact (mem_filter.mp m).1

theorem force_common (h : separates f L R A) {B P N : Finset I}
    (sub : B ⊆ A) (p : (P,N) ∈ pivotalPairs L R)
    (bad : ¬coversPair f P N B) : P ∩ N ⊆ A := by
  have size : (P ∩ N).card = 1 := (mem_filter.mp p).2
  obtain ⟨k,e⟩ := card_eq_one.mp size
  suffices k ∈ A by rw [e];exact singleton_subset_iff.mpr this
  by_contra outside
  have no : Disjoint (P ∩ N) A := by rw [e];simpa using outside
  apply bad
  intro i hi pi ni
  rcases h _ p no i (sub hi) pi ni with ⟨j,hj,ok⟩|⟨j,hj,ok⟩
  · exact Or.inl ⟨j,sdiff_subset_sdiff (Subset.refl _) sub hj,ok⟩
  exact Or.inr ⟨j,sdiff_subset_sdiff (Subset.refl _) sub hj,ok⟩

end Direct.Crown
