import Prophet58.RebateData00
import Prophet58.RebateData01
import Prophet58.RebateData02
import Prophet58.RebateData03
import Prophet58.RebateData04
import Prophet58.RebateData05
import Prophet58.RebateData06
import Prophet58.RebateData07
import Prophet58.RebateData08
import Prophet58.RebateData09
import Prophet58.RebateData10
import Prophet58.RebateData11
import Prophet58.RebateData12
import Prophet58.RebateData13
import Prophet58.RebateData14

namespace Prophet58.Rebate

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem complete : Certified := by
  refine ⟨mesh0,mesh120,?_,(join (join (join (join segment0_ok segment8_ok) (join segment16_ok segment24_ok)) (join (join segment32_ok segment40_ok) (join segment48_ok segment56_ok))) (join (join (join segment64_ok segment72_ok) (join segment80_ok segment88_ok)) (join (join segment96_ok segment104_ok) segment112_ok))),?_⟩
  · decide +kernel
  · decide +kernel

end Prophet58.Rebate
