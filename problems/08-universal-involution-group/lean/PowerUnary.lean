import PowerBase0
import PowerBase8
import PowerBase12
import PowerExtras0
import PowerExtras2
import PowerExtras4
import PowerExtras6

/-!
Kernel reduction of the 1,870 basic relations and the eight
supplementary relations. Every nonzero initial layer or contradiction
is handled by the same leaf checker.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid Batch

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

def uni : GridData where
  a := unary
  q := unarySquare
  spans := by
    intro x h c
    obtain ⟨k,_,e⟩ := unary_cover x h c
    exact ⟨k,e⟩
  squares := by
    intro A C k
    exact funext (fun i => on_square C k i)

theorem squares_ok : ∀ i < baseCount, (unaryTest unary unarySquare) i = true := by
  apply segments_sound (s := 128) (m := 15) (by decide) (by decide +kernel)
  rw [show List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] by decide +kernel]
  simp only [List.all_cons, List.all_nil,
      squares0, squares1, squares2, squares3, squares4, squares5, squares6,
      squares7, squares8, squares9, squares10, squares11, squares12, squares13,
      squares14] <;> rfl


theorem cases_ok : ∀ i < extraCount, (caseTest unary unarySize) i = true := by
  apply segments_sound (s := 1) (m := 8) (by decide) (by decide +kernel)
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.all_cons, List.all_nil,
      cases0, cases1, cases2, cases3, cases4, cases5, cases6,
      cases7] <;> rfl


theorem relations : Relations uni unarySize :=
  ⟨squares_ok,cases_ok⟩

#print axioms relations

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
