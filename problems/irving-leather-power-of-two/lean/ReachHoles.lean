import Meeting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Failure of reach between the ends of an exchange history

For arbitrary permutations, follow each starting label through
the successive sets of movers. Four distinct missing pairs are
required if one label is absent at two outputs or two labels are
absent at the same output. For an edge list of failures indexed by
incomparable last events, the number of edges is at most half the
number of participants on one side.
-/
namespace IrvingLeather.Reach
open Finset IrvingLeather.Meeting
open scoped Classical
noncomputable section

variable {n : ℕ} (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)

def holes : Finset (Fin n × Fin n) :=
  univ.filter fun p => ∀ t ≤ T, π t p.1 ≠ p.2

lemma outside {x y : Fin n} (miss : x ∉ past π T y) :
    x ≠ y ∧ (y, π 0 x) ∈ holes π T ∧ (x, π T y) ∈ holes π T := by
  refine ⟨?_,?_,?_⟩
  · intro h
    subst x
    exact miss (man_mem π T y)
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro t ht h
    change π t y = π 0 x at h
    have r := on_woman π (π t y) (Nat.zero_le t)
    rw [Equiv.symm_apply_apply,h,Equiv.symm_apply_apply] at r
    exact miss (on_man π y ht (r (man_mem π 0 x)))
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro t ht h
    change π t x = π T y at h
    have r := on_woman π (π t x) ht
    rw [Equiv.symm_apply_apply,h,Equiv.symm_apply_apply] at r
    exact miss (r (man_mem π t x))

private lemma four {A : Type} (s : Finset (A × A)) {i j k p q r : A}
    (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) (h : p ≠ q)
    (a : (i,p) ∈ s) (b : (i,q) ∈ s) (c : (j,r) ∈ s) (d : (k,r) ∈ s) :
    4 ≤ #s := by
  let u : Finset (A × A) := {(i,p),(i,q),(j,r),(k,r)}
  have sub : u ⊆ s := by
    intro x hx
    simp only [u,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
    · exact d
  have k4 : #u = 4 := by
    simp [u, card_insert_of_not_mem, e, f, g, h]
  exact k4.ge.trans (card_le_card sub)

theorem unique_input (small : #(holes π T) ≤ 3) {x z y : Fin n}
    (a : x ∉ past π T y) (b : z ∉ past π T y) : x = z := by
  by_contra ne
  obtain ⟨f,p,q⟩ := outside π T a
  obtain ⟨g,r,s⟩ := outside π T b
  have low := four (holes π T) f.symm g.symm ne ((π 0).injective.ne ne) p r q s
  omega

theorem unique_output (small : #(holes π T) ≤ 3) {x y z : Fin n}
    (a : x ∉ past π T y) (b : x ∉ past π T z) : y = z := by
  by_contra ne
  obtain ⟨f,p,q⟩ := outside π T a
  obtain ⟨g,r,s⟩ := outside π T b
  have low := four (holes π T) f g ne ((π T).injective.ne ne) q s p r
  omega

theorem packing {α β : Type} [PartialOrder β] (A : Finset α)
    (first last : α → β) (use : β → Finset (Fin n))
    (miss : ∀ i ∈ A, ¬first i ≤ last i)
    (cross : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → first i ≤ last j)
    (size : ∀ i ∈ A, 2 ≤ #(use (last i)))
    (line : ∀ i j x, x ∈ use i → x ∈ use j → i ≤ j ∨ j ≤ i) :
    #A * 2 ≤ n := by
  have dis : Set.PairwiseDisjoint (A : Set α) (fun i => use (last i)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    rcases line (last i) (last j) x hx hy with l | r
    · exact miss j hj ((cross j hj i hi ne.symm).trans l)
    · exact miss i hi ((cross i hi j hj ne).trans r)
  have high := (A.biUnion fun i => use (last i)).card_le_univ
  rw [card_biUnion dis,Fintype.card_fin] at high
  have low := sum_le_sum size
  simpa [Nat.mul_comm] using low.trans high

#print axioms unique_input
#print axioms unique_output
#print axioms packing
end
end IrvingLeather.Reach
