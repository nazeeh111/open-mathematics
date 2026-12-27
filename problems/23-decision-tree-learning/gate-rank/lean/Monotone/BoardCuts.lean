import Monotone.Slot

/-! Counting cut signatures, allowing arbitrary cut and board sets. -/
namespace CubeTree.BoardCuts
open Finset
variable {B A X : Type} [DecidableEq B]

theorem shared (Q D E : Finset B)
    (d : Q.card < 2*(Q ∩ D).card) (e : Q.card < 2*(Q ∩ E).card) :
    ∃ i, i ∈ Q ∧ i ∈ D ∧ i ∈ E := by
  have sub : (Q ∩ D) ∪ (Q ∩ E) ⊆ Q := union_subset inter_subset_left inter_subset_left
  have := card_le_card sub
  have := card_union_add_card_inter (Q ∩ D) (Q ∩ E)
  have pos : 0 < ((Q ∩ D) ∩ (Q ∩ E)).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  exact ⟨i,(mem_inter.mp (mem_inter.mp hi).1).1,(mem_inter.mp (mem_inter.mp hi).1).2,
    (mem_inter.mp (mem_inter.mp hi).2).2⟩

theorem remove (T Q R : Finset B) :
    (T ∩ Q).card ≤ ((T \ R) ∩ Q).card + (Q ∩ R).card := by
  have sub : T ∩ Q ⊆ (T \ R) ∩ Q ∪ Q ∩ R := by
    intro i hi
    obtain ⟨t,q⟩ := mem_inter.mp hi
    by_cases r : i ∈ R
    · exact mem_union_right _ (mem_inter.mpr ⟨q,r⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨t,r⟩,q⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem packing (Q : A → Finset B) (m r : ℕ) (E : Finset A) (T : Finset B)
    (sep : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (Q i ∩ Q j).card ≤ m)
    (large : ∀ i ∈ E, r + E.card*m ≤ (T ∩ Q i).card) :
    E.card * r ≤ T.card := by
  classical
  induction E using Finset.induction_on generalizing T with
  | empty => simp
  | @insert i E no ih =>
    simp only [card_insert_of_not_mem no, Nat.succ_mul] at large ⊢
    have left : E.card*r ≤ (T \ Q i).card := by
      apply ih
      · exact fun x hx y hy => sep x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
      · intro j hj
        have ne : j ≠ i := by intro e; subst j; contradiction
        have := sep j (mem_insert_of_mem hj) i (mem_insert_self _ _) ne
        have := large j (mem_insert_of_mem hj)
        have := remove T (Q j) (Q i)
        omega
    have := large i (mem_insert_self _ _)
    have := card_sdiff_add_card_inter T (Q i)
    omega

theorem few (Q : A → Finset B) (m b r : ℕ) (bad : Finset A) (T : Finset B)
    (sep : ∀ i j, i ≠ j → (Q i ∩ Q j).card ≤ m)
    (large : ∀ i ∈ bad, r+b*m ≤ (T ∩ Q i).card)
    (cheap : T.card < b*r) : bad.card < b := by
  by_contra h
  obtain ⟨E,sub,card⟩ := Finset.exists_subset_card_eq (le_of_not_gt h)
  have ok := packing Q m r E T (fun i _ j _ => sep i j)
    (by rw [card]; exact fun i hi => large i (sub hi))
  rw [card] at ok
  omega

theorem indistinct (bad : Finset A) (P : A → X → Bool) (Z : Finset X)
    (many : 2^bad.card < Z.card) :
    ∃ i ∈ Z, ∃ j ∈ Z, i ≠ j ∧ ∀ t ∈ bad, P t i = P t j := by
  classical
  let code : X → (↥bad → Bool) := fun i t => P t.val i
  by_contra no
  have bound : Z.card ≤ (univ : Finset (↥bad → Bool)).card := by
    refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
    intro i hi j hj h
    by_contra different
    exact no ⟨i,hi,j,hj,different,fun t ht => congrFun h ⟨t,ht⟩⟩
  have small : Z.card ≤ 2^bad.card := by simpa [Fintype.card_fun] using bound
  omega

theorem admissible (Q : A → Finset B) (P : A → X → Bool)
    (bad : Finset A) (all spoiled : Finset B) (Z : Finset X)
    (pool : ∀ t, Q t ⊆ all)
    (defect : ∀ t, (Q t).card ≤ 2*(Q t ∩ spoiled).card → t ∈ bad)
    (many : 2^bad.card < Z.card) :
    ∃ i ∈ Z, ∃ j ∈ Z, i ≠ j ∧ ∀ t, P t i ≠ P t j →
      (Q t).card < 2*(Q t ∩ (all \ spoiled)).card := by
  obtain ⟨i,hi,j,hj,ne,eq⟩ := indistinct bad P Z many
  refine ⟨i,hi,j,hj,ne,fun t crossed => ?_⟩
  have safe : 2*(Q t ∩ spoiled).card < (Q t).card :=
    lt_of_not_ge (fun h => crossed (eq t (defect t h)))
  have id : Q t ∩ (all \ spoiled) = Q t \ spoiled := by
    ext a
    simp only [mem_inter,mem_sdiff]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,pool t h.1,h.2⟩
  rw [id]
  have := card_sdiff_add_card_inter (Q t) spoiled
  omega

end CubeTree.BoardCuts
