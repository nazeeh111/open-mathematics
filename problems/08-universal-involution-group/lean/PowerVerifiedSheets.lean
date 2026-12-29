import PowerSheets0
import PowerSheets2
import PowerSheets4
import PowerSheets6

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

theorem verified : Valid sheets := by
  unfold Valid
  apply segments_sound (s := 64) (m := 8) (by decide) (by decide +kernel)
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel]
  simp only [List.all_cons,List.all_nil,
    part0,part1,part2,part3,part4,part5,part6,part7] <;> rfl

#print axioms verified
end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
