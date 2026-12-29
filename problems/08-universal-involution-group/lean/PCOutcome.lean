import PCBound
import PCCoverChecks

/-!
The remaining overlaps establish consistency. Comparing this coordinate
model with the ordinary group still requires the law on all pairs of
square-one elements.
-/

namespace UniversalInvolutionGroup.PC

open ColourDescent Certificate

set_option exponentiation.threshold 300

theorem table_model : ∃ A : Type, Nonempty (Coordinates table A) :=
  consistent passesEquations passesCover

theorem comparison (law : Admissible table) :
    HasOrder (2^268) ∧ ClassTen ∧ Factors ∧
    (∀ x, U.UpperTerm 10 x) ∧ ¬ ∀ x, U.UpperTerm 9 x :=
  endpoint passesNumbering passesEquations passesCover law

#print axioms table_model
#print axioms comparison

end UniversalInvolutionGroup.PC
