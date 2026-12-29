import Monotone.Opposite

/-! The two restrictions induced by deleting equal-sized parts of an
exceptional pair, and the common positions retained by the search. -/
namespace CubeTree.Orient
open Finset
variable {I : Type} [DecidableEq I]

def changed (r : ℕ) (A B X : Finset I) : Prop :=
  (r ≤ X.card ∧ X ≠ A) ∨ X = B

theorem cancelPins {P S X : Finset I} (sx : Disjoint P S) (xx : Disjoint P X) :
    P ∪ X = P ∪ S ↔ X = S := by
  refine ⟨fun eq => ?_,fun h => by rw [h]⟩
  apply Subset.antisymm
  · intro i ix
    have h : i ∈ P ∪ S := eq ▸ (mem_union_right P ix)
    exact (mem_union.mp h).resolve_left (disjoint_left.mp xx.symm ix)
  · intro i is
    have h : i ∈ P ∪ X := eq.symm ▸ (mem_union_right P is)
    exact (mem_union.mp h).resolve_left (disjoint_left.mp sx.symm is)

theorem absent {P B X : Finset I} (h : P.Nonempty) (d : Disjoint P B) :
    P ∪ X ≠ B := by
  obtain ⟨i,ip⟩ := h
  intro eq
  exact disjoint_left.mp d ip (eq ▸ (mem_union_left X ip))

/-- Pin as in the exceptional losing word. -/
theorem missing {A B P S X : Finset I} {r t : ℕ}
    (dec : A = P ∪ S) (ps : Disjoint P S) (px : Disjoint P X)
    (off : Disjoint P B) (ne : P.Nonempty) (rank : r = P.card + t) :
    changed r A B (P ∪ X) ↔ t ≤ X.card ∧ X ≠ S := by
  have no : P ∪ X ≠ B := absent ne off
  have same : P ∪ X = A ↔ X = S := by rw [dec]; exact cancelPins ps px
  unfold changed
  rw [card_union_of_disjoint px, rank, Nat.add_le_add_iff_left]
  simp only [ne_eq, same, no, or_false]

/-- Pin as in the exceptional winning word. -/
theorem extra {A B P S X : Finset I} {r t : ℕ}
    (dec : B = P ∪ S) (ps : Disjoint P S) (px : Disjoint P X)
    (off : Disjoint P A) (ne : P.Nonempty) (rank : r = P.card + (t+1)) :
    changed r A B (P ∪ X) ↔ t+1 ≤ X.card ∨ X = S := by
  have no : P ∪ X ≠ A := absent ne off
  have same : P ∪ X = B ↔ X = S := by rw [dec]; exact cancelPins ps px
  unfold changed
  rw [card_union_of_disjoint px, rank, Nat.add_le_add_iff_left]
  simp only [ne_eq, no, not_false_eq_true, same, and_true]

/-- An exception on each side, with no common pin, forces the odd order. -/
theorem order {E A B : Finset I} {r : ℕ} (a : A ⊆ E) (b : B ⊆ E)
    (apart : ∀ i ∈ E, i ∈ A ↔ i ∉ B)
    (na : A.card = r) (nb : B.card + 1 = r) :
    E.card + 1 = 2*r := by
  have dis : Disjoint A B := disjoint_left.mpr
    (fun i ia ib => (apart i (a ia)).mp ia ib)
  have eq : A ∪ B = E := by
    refine Subset.antisymm (union_subset a b) ?_
    intro i ie
    by_cases h : i ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ ((apart i ie).mpr h)
  have val := card_union_of_disjoint dis
  rw [eq] at val
  omega

theorem unique {E A B C : Finset I}
    (b : B ⊆ E) (c : C ⊆ E)
    (ab : ∀ i ∈ E, i ∈ A ↔ i ∉ B)
    (ac : ∀ i ∈ E, i ∈ A ↔ i ∉ C) :
    B = C := by
  ext i
  by_cases h : i ∈ E
  · exact not_iff_not.mp ((ab i h).symm.trans (ac i h))
  · exact iff_of_false (fun x => h (b x)) (fun x => h (c x))

end CubeTree.Orient
