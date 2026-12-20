import Prophet58.ChannelSpan
import Prophet58.ChannelData00
import Prophet58.ChannelData01
import Prophet58.ChannelData02
import Prophet58.ChannelData03
import Prophet58.ChannelData04
import Prophet58.ChannelData05
import Prophet58.ChannelData06
import Prophet58.ChannelData07
import Prophet58.ChannelData08
import Prophet58.ChannelData09
import Prophet58.ChannelData10
import Prophet58.ChannelData11
import Prophet58.ChannelData12
import Prophet58.ChannelData13
import Prophet58.ChannelData14
import Prophet58.ChannelData15
import Prophet58.ChannelData16
import Prophet58.ChannelData17
import Prophet58.ChannelData18
import Prophet58.ChannelData19
import Prophet58.ChannelData20
import Prophet58.ChannelData21
import Prophet58.ChannelData22
import Prophet58.ChannelData23
import Prophet58.ChannelData24
import Prophet58.ChannelData25
import Prophet58.ChannelData26
import Prophet58.ChannelData27
import Prophet58.ChannelData28
import Prophet58.ChannelData29

/-! Exactly the selection budgets from five through 4449. -/
namespace Prophet58.Channel

theorem checked : Covers 5 4449 := by
  refine combine (covers Data00.table Data00.checked) ?_
  refine combine (covers Data01.table Data01.checked) ?_
  refine combine (covers Data02.table Data02.checked) ?_
  refine combine (covers Data03.table Data03.checked) ?_
  refine combine (covers Data04.table Data04.checked) ?_
  refine combine (covers Data05.table Data05.checked) ?_
  refine combine (covers Data06.table Data06.checked) ?_
  refine combine (covers Data07.table Data07.checked) ?_
  refine combine (covers Data08.table Data08.checked) ?_
  refine combine (covers Data09.table Data09.checked) ?_
  refine combine (covers Data10.table Data10.checked) ?_
  refine combine (covers Data11.table Data11.checked) ?_
  refine combine (covers Data12.table Data12.checked) ?_
  refine combine (covers Data13.table Data13.checked) ?_
  refine combine (covers Data14.table Data14.checked) ?_
  refine combine (covers Data15.table Data15.checked) ?_
  refine combine (covers Data16.table Data16.checked) ?_
  refine combine (covers Data17.table Data17.checked) ?_
  refine combine (covers Data18.table Data18.checked) ?_
  refine combine (covers Data19.table Data19.checked) ?_
  refine combine (covers Data20.table Data20.checked) ?_
  refine combine (covers Data21.table Data21.checked) ?_
  refine combine (covers Data22.table Data22.checked) ?_
  refine combine (covers Data23.table Data23.checked) ?_
  refine combine (covers Data24.table Data24.checked) ?_
  refine combine (covers Data25.table Data25.checked) ?_
  refine combine (covers Data26.table Data26.checked) ?_
  refine combine (covers Data27.table Data27.checked) ?_
  refine combine (covers Data28.table Data28.checked) ?_
  exact covers Data29.table Data29.checked

end Prophet58.Channel
