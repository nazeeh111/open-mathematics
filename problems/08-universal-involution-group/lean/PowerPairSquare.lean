import PowerCommutator
import PowerTrimSquare
import PowerMiddleSquare

/-! Apply both checked identities to the actual commutator square. -/

namespace UniversalInvolutionGroup.PC.Power.Batch

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

theorem on_pair {A : Type} (C : Coordinates table A) (k : Nat) (i : Index) :
    pairBit C i (both (Grid.bit binary k)) = Grid.bit binarySquare k i := by
  have h := checked_bits C k mid_checked i
  have e : value C k (pairList binary) = value C k (sqList mid) :=
    short_sound C k no_marks comm_checked
  rw [← e] at h
  simp only [pairList,value_append,(ordered_sound C k (commList binary)).2] at h
  simp only [commList,value_append,value_reverse,value_input] at h
  exact h

#print axioms on_pair
end UniversalInvolutionGroup.PC.Power.Batch
