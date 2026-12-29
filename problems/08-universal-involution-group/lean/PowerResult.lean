import PowerUnary
import PowerLaw
import PowerPairSquare
import PowerControls

/-! The fourth-power condition for any pair of square-one elements
in the group with the checked normal forms. -/

namespace UniversalInvolutionGroup.PC

open Power Power.Batch Power.Ideal Power.Ideal.Concrete

def dualGrid : BinaryData where
  a := binary
  ans := binarySquare
  spans := by
    intro x h c
    obtain ⟨k,_,e⟩ := binary_cover x h c
    exact ⟨k,e⟩
  result := by
    intro A C k i
    exact on_pair C k i

theorem table_admissible : Admissible table := by
  refine all_pairs dualGrid relations.valid_rows ?_ checked
  intro A C i
  unfold rows
  split
  · exact relations.zero_base C _
  · exact relations.zero_extra unary_cover C _

#print axioms table_admissible

end UniversalInvolutionGroup.PC
