import PowerGrouped

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option exponentiation.threshold 512

private def groups224 : Groups := powerGroups% 224

theorem cert224 : Certified 224 :=
  certified_of_groups 224 (by decide) groups224 (by decide +kernel)

#print axioms cert224

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
