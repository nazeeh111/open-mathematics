import PCEndpoint
import PCColumnChecks
import PCEquationChecks

/-!
The order and class bounds for the ordinary group follow from the
numbering and equation checks alone. This module uses neither consistency
of the presentation nor a lower model satisfying the pair law.
-/

namespace UniversalInvolutionGroup.PC

open ColourDescent Certificate

set_option exponentiation.threshold 300

theorem table_presents : Presented :=
  rules_exact passesNumbering passesEquations

theorem g4_cover : ∃ l : List G4, l.length = 2^268 ∧ ∀ x, x ∈ l :=
  cover_upper passesNumbering passesEquations

theorem largest_bound {A : Type u} (G : GroupLaws A) (s : Fin 4 → A)
    (h : G.FourInvolutions s) :
    ∃ l : List A, l.length ≤ 2^268 ∧ l.Nodup ∧ ∀ x, x ∈ l :=
  involution_bound g4_cover G s h

theorem g4_class_bound (x : G4) : U.UpperTerm 10 x := height_ten table_presents x

theorem g4_upper_order : ∃ l : List G4, l.length ≤ 2^268 ∧ l.Nodup ∧ ∀ x, x ∈ l :=
  largest_bound U gen four_witness.1

#print axioms table_presents
#print axioms g4_cover
#print axioms largest_bound
#print axioms g4_class_bound
#print axioms g4_upper_order

end UniversalInvolutionGroup.PC
