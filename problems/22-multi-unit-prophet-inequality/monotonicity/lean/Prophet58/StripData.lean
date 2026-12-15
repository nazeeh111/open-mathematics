import Prophet58.StripData00
import Prophet58.StripData01
import Prophet58.StripData02
import Prophet58.StripData03
import Prophet58.StripData04
import Prophet58.StripData05
import Prophet58.StripData06
import Prophet58.StripData07
import Prophet58.StripData08
import Prophet58.StripData09
import Prophet58.StripData10
import Prophet58.StripData11
import Prophet58.StripData12
import Prophet58.StripData13
import Prophet58.StripData14
import Prophet58.StripData15
import Prophet58.StripData16
import Prophet58.StripData17
import Prophet58.StripData18
import Prophet58.StripData19
import Prophet58.StripData20
import Prophet58.StripData21
import Prophet58.StripData22
import Prophet58.StripData23
import Prophet58.StripData24
import Prophet58.StripData25
import Prophet58.StripData26

namespace Prophet58.Strip

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem complete : Certified := by
  refine ⟨mesh0,mesh216,?_,(join (join (join (join (join segment0_ok segment8_ok) (join segment16_ok segment24_ok)) (join (join segment32_ok segment40_ok) (join segment48_ok segment56_ok))) (join (join (join segment64_ok segment72_ok) (join segment80_ok segment88_ok)) (join (join segment96_ok segment104_ok) (join segment112_ok segment120_ok)))) (join (join (join (join segment128_ok segment136_ok) (join segment144_ok segment152_ok)) (join (join segment160_ok segment168_ok) (join segment176_ok segment184_ok))) (join (join segment192_ok segment200_ok) segment208_ok))),?_⟩
  · decide +kernel
  · decide +kernel

end Prophet58.Strip
