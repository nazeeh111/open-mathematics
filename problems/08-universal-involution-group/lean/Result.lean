import PCOutcome
import PowerResult

/-!
Problem 20.50 of the Kourovka Notebook. The theorem is about the
ordinary universal four-generator group with the square-one pair
law. No external hypothesis on the model or on a computation remains.
-/

namespace UniversalInvolutionGroup

open ColourDescent PC

set_option exponentiation.threshold 300

theorem kourovka_20_50 :
    (∃ l : List (Universal 4), l.length = 2^268 ∧ l.Nodup ∧ ∀ x, x ∈ l) ∧
    ClassTen ∧ Factors ∧
    (∀ x, U.UpperTerm 10 x) ∧ ¬ ∀ x, U.UpperTerm 9 x :=
  comparison table_admissible

theorem four_involution_order :
    U.FourInvolutions gen ∧ (∀ i j : Fin 4, i ≠ j → gen i ≠ gen j) ∧
    (∀ x : G4, ∃ i : Fin (2^268), PC.repr U basis i.val = x ∧
      ∀ j : Fin (2^268), PC.repr U basis j.val = x → j = i) ∧
    ∀ (A : Type u) (G : GroupLaws A) (s : Fin 4 → A), G.FourInvolutions s →
      ∃ l : List A, l.length ≤ 2^268 ∧ l.Nodup ∧ ∀ x, x ∈ l :=
  sharp_order table_presents g4_cover table_model table_admissible

theorem largest_four {A : Type u} (N : Model 4 A)
    (generated : ∀ x, ∃ t, UniversalInvolutionGroup.eval N t = x) :
    ∃ l : List A, l.length = 2^268 ∧ ∀ x, x ∈ l :=
  cover_models kourovka_20_50.1 N generated

#print axioms kourovka_20_50
#print axioms four_involution_order
#print axioms largest_four

end UniversalInvolutionGroup
