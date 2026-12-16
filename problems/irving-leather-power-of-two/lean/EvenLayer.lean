import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Closed sets and compatible pairings

The induced permutation of an adjoining cycle sends the positions in S to
their successor positions. Its internal directed transfers have cardinality
|S ∩ f(S)|. These lemmas also apply to any permutation of the positions.
-/
namespace IrvingLeather.EvenLayer
open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

/-- The two closed sets have a common window of length at least |A|−2.
The no-return bound on its intersection and the absence of an isolated
singleton force nesting or disjointness. -/
theorem protected_sets (A B : Finset α) (L : ℕ) (hwin : A.card ≤ L + 2)
    (cap : (A ∩ B).Nonempty → L + 1 ≤ (A ∩ B).card)
    (hdiff : (A \ B).card ≠ 1) :
    Disjoint A B ∨ A ⊆ B := by
  by_cases h : (A ∩ B).Nonempty
  · have c := cap h
    have w := card_sdiff_add_card_inter A B
    have z : (A \ B).card = 0 := by omega
    exact Or.inr (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z))
  · exact Or.inl (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))

variable [Fintype α]

def Small (A : Finset α) : Prop := 2*A.card ≤ Fintype.card α

lemma small_cover (A B : Finset α) (ha : Small A) (hb : Small B)
    (h : A ∪ B = univ) : Disjoint A B := by
  have u := card_union_add_card_inter A B
  rw [h,card_univ] at u
  unfold Small at ha hb
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

/-- A pair of compatible cuts, each oriented towards its small side,
gives a laminar pair of subsets. -/
theorem orient (A B : Finset α) (ha : Small A) (hb : Small B)
    (hc : Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = univ) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  rcases hc with d | s | t | u
  · exact Or.inl d
  · exact Or.inr (Or.inl s)
  · exact Or.inr (Or.inr t)
  · exact Or.inl (small_cover A B ha hb u)

/-- The two reconnections of a pair of allowed visits. -/
theorem switch {β : Type*} (a b c d : β) (h : a ≠ b) (g : c ≠ d) :
    (a ≠ c ∧ b ≠ d) ∨ (a ≠ d ∧ b ≠ c) := by
  by_cases ac : a = c
  · subst c
    exact Or.inr ⟨g, Ne.symm h⟩
  by_cases bd : b = d
  · subst d
    exact Or.inr ⟨h, Ne.symm g⟩
  exact Or.inl ⟨ac,bd⟩

def internal (f : Equiv.Perm α) (S : Finset α) := (S ∩ S.image f).card

lemma internal_identity (f : Equiv.Perm α) (S : Finset α) :
    internal f S + Fintype.card α = 2*S.card + internal f (univ \ S) := by
  have h : (univ \ S) ∩ (univ \ S).image f = univ \ (S ∪ S.image f) := by
    ext i
    have memi (T : Finset α) : i ∈ T.image f ↔ f.symm i ∈ T := by
      constructor
      · intro a
        obtain ⟨j,hj,rfl⟩ := mem_image.mp a
        simpa using hj
      · intro a
        exact mem_image.mpr ⟨f.symm i,a,f.apply_symm_apply i⟩
    simp only [mem_inter,memi,mem_sdiff,mem_univ,mem_union,true_and,not_or]
  unfold internal
  rw [h]
  have u := card_union_add_card_inter S (S.image f)
  rw [card_image_of_injective S f.injective] at u
  have z := card_sdiff_add_card_inter (univ : Finset α) (S ∪ S.image f)
  rw [univ_inter,card_univ] at z
  omega

/-- Protecting either side of a cut gives a minimum number of internal
directed transfers. In the pairing case each inner pair accounts for two. -/
theorem minimum (p f : Equiv.Perm α) (S : Finset α)
    (hp : Disjoint S (S.image p) ∨
          Disjoint (univ \ S) ((univ \ S).image p)) :
    internal p S ≤ internal f S := by
  have idp := internal_identity p S
  have idf := internal_identity f S
  rcases hp with h | h
  · have he : internal p S = 0 := by
      unfold internal
      rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
    omega
  · have he : internal p (univ \ S) = 0 := by
      unfold internal
      rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
    omega

/-- The directed capacity at the two ends of an isolated set implies
the swap capacity used in the finite calculation. -/
theorem refine_capacity {ι : Type*} {E : ι → Type*} [∀ i, Fintype (E i)]
    (I J : Finset ι) (r L : ℕ) (S : (i : ι) → Finset (E i))
    (p f : (i : ι) → Equiv.Perm (E i))
    (minimizes : ∀ i, Disjoint (S i) ((S i).image (p i)) ∨
      Disjoint (univ \ S i) ((univ \ S i).image (p i)))
    (cap : 2*r*(L+1) + (∑ i ∈ I, internal (f i) (S i)) +
              (∑ i ∈ J, internal (f i) (S i)) ≤ 2*r*(2*r))
    (c d : ℕ) (hc : (∑ i ∈ I, internal (p i) (S i)) = 2*c)
    (hd : (∑ i ∈ J, internal (p i) (S i)) = 2*d) :
    r*(L+1)+c+d ≤ r*(2*r) := by
  have bound (T : Finset ι) : (∑ i ∈ T, internal (p i) (S i)) ≤
      ∑ i ∈ T, internal (f i) (S i) :=
    sum_le_sum fun i _ => minimum (p i) (f i) (S i) (minimizes i)
  have a := bound I
  have b := bound J
  rw [Nat.mul_assoc 2 r (L+1), Nat.mul_assoc 2 r (2*r)] at cap
  omega

#print axioms protected_sets
#print axioms orient
#print axioms switch
#print axioms internal_identity
#print axioms minimum
#print axioms refine_capacity
end
end IrvingLeather.EvenLayer
