import Prophet58.DilationBudget
import Prophet58.ChannelData

/-! Scalar tests and exact references to the checked spline tables. -/
namespace Prophet58.Dilation
open Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem source00 : Spline (clearPrices Data00.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data00.m.task Data00.initial Data00.steps = true
  unfold Data00.steps
  refine panel_cons Data00.step00 ?_
  refine panel_cons Data00.step01 ?_
  refine panel_cons Data00.step02 ?_
  refine panel_cons Data00.step03 ?_
  refine panel_cons Data00.step04 ?_
  refine panel_cons Data00.step05 ?_
  refine panel_cons Data00.step06 ?_
  refine panel_cons Data00.step07 ?_
  refine panel_cons Data00.step08 ?_
  refine panel_cons Data00.step09 ?_
  refine panel_cons Data00.step10 ?_
  refine panel_cons Data00.step11 ?_
  refine panel_cons Data00.step12 ?_
  refine panel_cons Data00.step13 ?_
  refine panel_cons Data00.step14 ?_
  refine panel_cons Data00.step15 ?_
  refine panel_cons Data00.step16 ?_
  refine panel_cons Data00.step17 ?_
  refine panel_cons Data00.step18 ?_
  refine panel_cons Data00.step19 ?_
  refine panel_cons Data00.step20 ?_
  refine panel_cons Data00.step21 ?_
  refine panel_cons Data00.step22 ?_
  refine panel_cons Data00.step23 ?_
  refine panel_cons Data00.step24 ?_
  refine panel_cons Data00.step25 ?_
  refine panel_cons Data00.step26 ?_
  refine panel_cons Data00.step27 ?_
  refine panel_cons Data00.step28 ?_
  refine panel_cons Data00.step29 ?_
  refine panel_cons Data00.step30 ?_
  refine panel_cons Data00.step31 ?_
  refine panel_cons Data00.step32 ?_
  refine panel_cons Data00.step33 ?_
  refine panel_cons Data00.step34 ?_
  refine panel_cons Data00.step35 ?_
  refine panel_cons Data00.step36 ?_
  refine panel_cons Data00.step37 ?_
  refine panel_cons Data00.step38 ?_
  exact panel_last Data00.step39

theorem source01 : Spline (clearPrices Data01.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data01.m.task Data01.initial Data01.steps = true
  unfold Data01.steps
  refine panel_cons Data01.step00 ?_
  refine panel_cons Data01.step01 ?_
  refine panel_cons Data01.step02 ?_
  refine panel_cons Data01.step03 ?_
  refine panel_cons Data01.step04 ?_
  refine panel_cons Data01.step05 ?_
  refine panel_cons Data01.step06 ?_
  refine panel_cons Data01.step07 ?_
  refine panel_cons Data01.step08 ?_
  refine panel_cons Data01.step09 ?_
  refine panel_cons Data01.step10 ?_
  refine panel_cons Data01.step11 ?_
  refine panel_cons Data01.step12 ?_
  refine panel_cons Data01.step13 ?_
  refine panel_cons Data01.step14 ?_
  refine panel_cons Data01.step15 ?_
  refine panel_cons Data01.step16 ?_
  refine panel_cons Data01.step17 ?_
  refine panel_cons Data01.step18 ?_
  refine panel_cons Data01.step19 ?_
  refine panel_cons Data01.step20 ?_
  refine panel_cons Data01.step21 ?_
  refine panel_cons Data01.step22 ?_
  refine panel_cons Data01.step23 ?_
  refine panel_cons Data01.step24 ?_
  refine panel_cons Data01.step25 ?_
  refine panel_cons Data01.step26 ?_
  refine panel_cons Data01.step27 ?_
  refine panel_cons Data01.step28 ?_
  refine panel_cons Data01.step29 ?_
  refine panel_cons Data01.step30 ?_
  refine panel_cons Data01.step31 ?_
  refine panel_cons Data01.step32 ?_
  refine panel_cons Data01.step33 ?_
  refine panel_cons Data01.step34 ?_
  refine panel_cons Data01.step35 ?_
  refine panel_cons Data01.step36 ?_
  refine panel_cons Data01.step37 ?_
  refine panel_cons Data01.step38 ?_
  exact panel_last Data01.step39

theorem source02 : Spline (clearPrices Data02.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data02.m.task Data02.initial Data02.steps = true
  unfold Data02.steps
  refine panel_cons Data02.step00 ?_
  refine panel_cons Data02.step01 ?_
  refine panel_cons Data02.step02 ?_
  refine panel_cons Data02.step03 ?_
  refine panel_cons Data02.step04 ?_
  refine panel_cons Data02.step05 ?_
  refine panel_cons Data02.step06 ?_
  refine panel_cons Data02.step07 ?_
  refine panel_cons Data02.step08 ?_
  refine panel_cons Data02.step09 ?_
  refine panel_cons Data02.step10 ?_
  refine panel_cons Data02.step11 ?_
  refine panel_cons Data02.step12 ?_
  refine panel_cons Data02.step13 ?_
  refine panel_cons Data02.step14 ?_
  refine panel_cons Data02.step15 ?_
  refine panel_cons Data02.step16 ?_
  refine panel_cons Data02.step17 ?_
  refine panel_cons Data02.step18 ?_
  refine panel_cons Data02.step19 ?_
  refine panel_cons Data02.step20 ?_
  refine panel_cons Data02.step21 ?_
  refine panel_cons Data02.step22 ?_
  refine panel_cons Data02.step23 ?_
  refine panel_cons Data02.step24 ?_
  refine panel_cons Data02.step25 ?_
  refine panel_cons Data02.step26 ?_
  refine panel_cons Data02.step27 ?_
  refine panel_cons Data02.step28 ?_
  refine panel_cons Data02.step29 ?_
  refine panel_cons Data02.step30 ?_
  refine panel_cons Data02.step31 ?_
  refine panel_cons Data02.step32 ?_
  refine panel_cons Data02.step33 ?_
  refine panel_cons Data02.step34 ?_
  refine panel_cons Data02.step35 ?_
  refine panel_cons Data02.step36 ?_
  refine panel_cons Data02.step37 ?_
  refine panel_cons Data02.step38 ?_
  exact panel_last Data02.step39

theorem source03 : Spline (clearPrices Data03.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data03.m.task Data03.initial Data03.steps = true
  unfold Data03.steps
  refine panel_cons Data03.step00 ?_
  refine panel_cons Data03.step01 ?_
  refine panel_cons Data03.step02 ?_
  refine panel_cons Data03.step03 ?_
  refine panel_cons Data03.step04 ?_
  refine panel_cons Data03.step05 ?_
  refine panel_cons Data03.step06 ?_
  refine panel_cons Data03.step07 ?_
  refine panel_cons Data03.step08 ?_
  refine panel_cons Data03.step09 ?_
  refine panel_cons Data03.step10 ?_
  refine panel_cons Data03.step11 ?_
  refine panel_cons Data03.step12 ?_
  refine panel_cons Data03.step13 ?_
  refine panel_cons Data03.step14 ?_
  refine panel_cons Data03.step15 ?_
  refine panel_cons Data03.step16 ?_
  refine panel_cons Data03.step17 ?_
  refine panel_cons Data03.step18 ?_
  refine panel_cons Data03.step19 ?_
  refine panel_cons Data03.step20 ?_
  refine panel_cons Data03.step21 ?_
  refine panel_cons Data03.step22 ?_
  refine panel_cons Data03.step23 ?_
  refine panel_cons Data03.step24 ?_
  refine panel_cons Data03.step25 ?_
  refine panel_cons Data03.step26 ?_
  refine panel_cons Data03.step27 ?_
  refine panel_cons Data03.step28 ?_
  refine panel_cons Data03.step29 ?_
  refine panel_cons Data03.step30 ?_
  refine panel_cons Data03.step31 ?_
  refine panel_cons Data03.step32 ?_
  refine panel_cons Data03.step33 ?_
  refine panel_cons Data03.step34 ?_
  refine panel_cons Data03.step35 ?_
  refine panel_cons Data03.step36 ?_
  refine panel_cons Data03.step37 ?_
  refine panel_cons Data03.step38 ?_
  exact panel_last Data03.step39

theorem source04 : Spline (clearPrices Data04.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data04.m.task Data04.initial Data04.steps = true
  unfold Data04.steps
  refine panel_cons Data04.step00 ?_
  refine panel_cons Data04.step01 ?_
  refine panel_cons Data04.step02 ?_
  refine panel_cons Data04.step03 ?_
  refine panel_cons Data04.step04 ?_
  refine panel_cons Data04.step05 ?_
  refine panel_cons Data04.step06 ?_
  refine panel_cons Data04.step07 ?_
  refine panel_cons Data04.step08 ?_
  refine panel_cons Data04.step09 ?_
  refine panel_cons Data04.step10 ?_
  refine panel_cons Data04.step11 ?_
  refine panel_cons Data04.step12 ?_
  refine panel_cons Data04.step13 ?_
  refine panel_cons Data04.step14 ?_
  refine panel_cons Data04.step15 ?_
  refine panel_cons Data04.step16 ?_
  refine panel_cons Data04.step17 ?_
  refine panel_cons Data04.step18 ?_
  refine panel_cons Data04.step19 ?_
  refine panel_cons Data04.step20 ?_
  refine panel_cons Data04.step21 ?_
  refine panel_cons Data04.step22 ?_
  refine panel_cons Data04.step23 ?_
  refine panel_cons Data04.step24 ?_
  refine panel_cons Data04.step25 ?_
  refine panel_cons Data04.step26 ?_
  refine panel_cons Data04.step27 ?_
  refine panel_cons Data04.step28 ?_
  refine panel_cons Data04.step29 ?_
  refine panel_cons Data04.step30 ?_
  refine panel_cons Data04.step31 ?_
  refine panel_cons Data04.step32 ?_
  refine panel_cons Data04.step33 ?_
  refine panel_cons Data04.step34 ?_
  refine panel_cons Data04.step35 ?_
  refine panel_cons Data04.step36 ?_
  refine panel_cons Data04.step37 ?_
  refine panel_cons Data04.step38 ?_
  exact panel_last Data04.step39

theorem source05 : Spline (clearPrices Data05.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data05.m.task Data05.initial Data05.steps = true
  unfold Data05.steps
  refine panel_cons Data05.step00 ?_
  refine panel_cons Data05.step01 ?_
  refine panel_cons Data05.step02 ?_
  refine panel_cons Data05.step03 ?_
  refine panel_cons Data05.step04 ?_
  refine panel_cons Data05.step05 ?_
  refine panel_cons Data05.step06 ?_
  refine panel_cons Data05.step07 ?_
  refine panel_cons Data05.step08 ?_
  refine panel_cons Data05.step09 ?_
  refine panel_cons Data05.step10 ?_
  refine panel_cons Data05.step11 ?_
  refine panel_cons Data05.step12 ?_
  refine panel_cons Data05.step13 ?_
  refine panel_cons Data05.step14 ?_
  refine panel_cons Data05.step15 ?_
  refine panel_cons Data05.step16 ?_
  refine panel_cons Data05.step17 ?_
  refine panel_cons Data05.step18 ?_
  refine panel_cons Data05.step19 ?_
  refine panel_cons Data05.step20 ?_
  refine panel_cons Data05.step21 ?_
  refine panel_cons Data05.step22 ?_
  refine panel_cons Data05.step23 ?_
  refine panel_cons Data05.step24 ?_
  refine panel_cons Data05.step25 ?_
  refine panel_cons Data05.step26 ?_
  refine panel_cons Data05.step27 ?_
  refine panel_cons Data05.step28 ?_
  refine panel_cons Data05.step29 ?_
  refine panel_cons Data05.step30 ?_
  refine panel_cons Data05.step31 ?_
  refine panel_cons Data05.step32 ?_
  refine panel_cons Data05.step33 ?_
  refine panel_cons Data05.step34 ?_
  refine panel_cons Data05.step35 ?_
  refine panel_cons Data05.step36 ?_
  refine panel_cons Data05.step37 ?_
  refine panel_cons Data05.step38 ?_
  refine panel_cons Data05.step39 ?_
  refine panel_cons Data05.step40 ?_
  refine panel_cons Data05.step41 ?_
  refine panel_cons Data05.step42 ?_
  refine panel_cons Data05.step43 ?_
  exact panel_last Data05.step44

theorem source06 : Spline (clearPrices Data06.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data06.m.task Data06.initial Data06.steps = true
  unfold Data06.steps
  refine panel_cons Data06.step00 ?_
  refine panel_cons Data06.step01 ?_
  refine panel_cons Data06.step02 ?_
  refine panel_cons Data06.step03 ?_
  refine panel_cons Data06.step04 ?_
  refine panel_cons Data06.step05 ?_
  refine panel_cons Data06.step06 ?_
  refine panel_cons Data06.step07 ?_
  refine panel_cons Data06.step08 ?_
  refine panel_cons Data06.step09 ?_
  refine panel_cons Data06.step10 ?_
  refine panel_cons Data06.step11 ?_
  refine panel_cons Data06.step12 ?_
  refine panel_cons Data06.step13 ?_
  refine panel_cons Data06.step14 ?_
  refine panel_cons Data06.step15 ?_
  refine panel_cons Data06.step16 ?_
  refine panel_cons Data06.step17 ?_
  refine panel_cons Data06.step18 ?_
  refine panel_cons Data06.step19 ?_
  refine panel_cons Data06.step20 ?_
  refine panel_cons Data06.step21 ?_
  refine panel_cons Data06.step22 ?_
  refine panel_cons Data06.step23 ?_
  refine panel_cons Data06.step24 ?_
  refine panel_cons Data06.step25 ?_
  refine panel_cons Data06.step26 ?_
  refine panel_cons Data06.step27 ?_
  refine panel_cons Data06.step28 ?_
  refine panel_cons Data06.step29 ?_
  refine panel_cons Data06.step30 ?_
  refine panel_cons Data06.step31 ?_
  refine panel_cons Data06.step32 ?_
  refine panel_cons Data06.step33 ?_
  refine panel_cons Data06.step34 ?_
  refine panel_cons Data06.step35 ?_
  refine panel_cons Data06.step36 ?_
  refine panel_cons Data06.step37 ?_
  refine panel_cons Data06.step38 ?_
  exact panel_last Data06.step39

theorem source07 : Spline (clearPrices Data07.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data07.m.task Data07.initial Data07.steps = true
  unfold Data07.steps
  refine panel_cons Data07.step00 ?_
  refine panel_cons Data07.step01 ?_
  refine panel_cons Data07.step02 ?_
  refine panel_cons Data07.step03 ?_
  refine panel_cons Data07.step04 ?_
  refine panel_cons Data07.step05 ?_
  refine panel_cons Data07.step06 ?_
  refine panel_cons Data07.step07 ?_
  refine panel_cons Data07.step08 ?_
  refine panel_cons Data07.step09 ?_
  refine panel_cons Data07.step10 ?_
  refine panel_cons Data07.step11 ?_
  refine panel_cons Data07.step12 ?_
  refine panel_cons Data07.step13 ?_
  refine panel_cons Data07.step14 ?_
  refine panel_cons Data07.step15 ?_
  refine panel_cons Data07.step16 ?_
  refine panel_cons Data07.step17 ?_
  refine panel_cons Data07.step18 ?_
  refine panel_cons Data07.step19 ?_
  refine panel_cons Data07.step20 ?_
  refine panel_cons Data07.step21 ?_
  refine panel_cons Data07.step22 ?_
  refine panel_cons Data07.step23 ?_
  refine panel_cons Data07.step24 ?_
  refine panel_cons Data07.step25 ?_
  refine panel_cons Data07.step26 ?_
  refine panel_cons Data07.step27 ?_
  refine panel_cons Data07.step28 ?_
  refine panel_cons Data07.step29 ?_
  refine panel_cons Data07.step30 ?_
  refine panel_cons Data07.step31 ?_
  refine panel_cons Data07.step32 ?_
  refine panel_cons Data07.step33 ?_
  refine panel_cons Data07.step34 ?_
  refine panel_cons Data07.step35 ?_
  refine panel_cons Data07.step36 ?_
  refine panel_cons Data07.step37 ?_
  refine panel_cons Data07.step38 ?_
  exact panel_last Data07.step39

theorem source08 : Spline (clearPrices Data08.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data08.m.task Data08.initial Data08.steps = true
  unfold Data08.steps
  refine panel_cons Data08.step00 ?_
  refine panel_cons Data08.step01 ?_
  refine panel_cons Data08.step02 ?_
  refine panel_cons Data08.step03 ?_
  refine panel_cons Data08.step04 ?_
  refine panel_cons Data08.step05 ?_
  refine panel_cons Data08.step06 ?_
  refine panel_cons Data08.step07 ?_
  refine panel_cons Data08.step08 ?_
  refine panel_cons Data08.step09 ?_
  refine panel_cons Data08.step10 ?_
  refine panel_cons Data08.step11 ?_
  refine panel_cons Data08.step12 ?_
  refine panel_cons Data08.step13 ?_
  refine panel_cons Data08.step14 ?_
  refine panel_cons Data08.step15 ?_
  refine panel_cons Data08.step16 ?_
  refine panel_cons Data08.step17 ?_
  refine panel_cons Data08.step18 ?_
  refine panel_cons Data08.step19 ?_
  refine panel_cons Data08.step20 ?_
  refine panel_cons Data08.step21 ?_
  refine panel_cons Data08.step22 ?_
  refine panel_cons Data08.step23 ?_
  refine panel_cons Data08.step24 ?_
  refine panel_cons Data08.step25 ?_
  refine panel_cons Data08.step26 ?_
  refine panel_cons Data08.step27 ?_
  refine panel_cons Data08.step28 ?_
  refine panel_cons Data08.step29 ?_
  refine panel_cons Data08.step30 ?_
  refine panel_cons Data08.step31 ?_
  refine panel_cons Data08.step32 ?_
  refine panel_cons Data08.step33 ?_
  refine panel_cons Data08.step34 ?_
  refine panel_cons Data08.step35 ?_
  refine panel_cons Data08.step36 ?_
  refine panel_cons Data08.step37 ?_
  refine panel_cons Data08.step38 ?_
  exact panel_last Data08.step39

theorem source09 : Spline (clearPrices Data09.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data09.m.task Data09.initial Data09.steps = true
  unfold Data09.steps
  refine panel_cons Data09.step00 ?_
  refine panel_cons Data09.step01 ?_
  refine panel_cons Data09.step02 ?_
  refine panel_cons Data09.step03 ?_
  refine panel_cons Data09.step04 ?_
  refine panel_cons Data09.step05 ?_
  refine panel_cons Data09.step06 ?_
  refine panel_cons Data09.step07 ?_
  refine panel_cons Data09.step08 ?_
  refine panel_cons Data09.step09 ?_
  refine panel_cons Data09.step10 ?_
  refine panel_cons Data09.step11 ?_
  refine panel_cons Data09.step12 ?_
  refine panel_cons Data09.step13 ?_
  refine panel_cons Data09.step14 ?_
  refine panel_cons Data09.step15 ?_
  refine panel_cons Data09.step16 ?_
  refine panel_cons Data09.step17 ?_
  refine panel_cons Data09.step18 ?_
  refine panel_cons Data09.step19 ?_
  refine panel_cons Data09.step20 ?_
  refine panel_cons Data09.step21 ?_
  refine panel_cons Data09.step22 ?_
  refine panel_cons Data09.step23 ?_
  refine panel_cons Data09.step24 ?_
  refine panel_cons Data09.step25 ?_
  refine panel_cons Data09.step26 ?_
  refine panel_cons Data09.step27 ?_
  refine panel_cons Data09.step28 ?_
  refine panel_cons Data09.step29 ?_
  refine panel_cons Data09.step30 ?_
  refine panel_cons Data09.step31 ?_
  refine panel_cons Data09.step32 ?_
  refine panel_cons Data09.step33 ?_
  refine panel_cons Data09.step34 ?_
  refine panel_cons Data09.step35 ?_
  refine panel_cons Data09.step36 ?_
  refine panel_cons Data09.step37 ?_
  refine panel_cons Data09.step38 ?_
  exact panel_last Data09.step39

theorem source10 : Spline (clearPrices Data10.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data10.m.task Data10.initial Data10.steps = true
  unfold Data10.steps
  refine panel_cons Data10.step00 ?_
  refine panel_cons Data10.step01 ?_
  refine panel_cons Data10.step02 ?_
  refine panel_cons Data10.step03 ?_
  refine panel_cons Data10.step04 ?_
  refine panel_cons Data10.step05 ?_
  refine panel_cons Data10.step06 ?_
  refine panel_cons Data10.step07 ?_
  refine panel_cons Data10.step08 ?_
  refine panel_cons Data10.step09 ?_
  refine panel_cons Data10.step10 ?_
  refine panel_cons Data10.step11 ?_
  refine panel_cons Data10.step12 ?_
  refine panel_cons Data10.step13 ?_
  refine panel_cons Data10.step14 ?_
  refine panel_cons Data10.step15 ?_
  refine panel_cons Data10.step16 ?_
  refine panel_cons Data10.step17 ?_
  refine panel_cons Data10.step18 ?_
  refine panel_cons Data10.step19 ?_
  refine panel_cons Data10.step20 ?_
  refine panel_cons Data10.step21 ?_
  refine panel_cons Data10.step22 ?_
  refine panel_cons Data10.step23 ?_
  refine panel_cons Data10.step24 ?_
  refine panel_cons Data10.step25 ?_
  refine panel_cons Data10.step26 ?_
  refine panel_cons Data10.step27 ?_
  refine panel_cons Data10.step28 ?_
  refine panel_cons Data10.step29 ?_
  refine panel_cons Data10.step30 ?_
  refine panel_cons Data10.step31 ?_
  refine panel_cons Data10.step32 ?_
  refine panel_cons Data10.step33 ?_
  refine panel_cons Data10.step34 ?_
  refine panel_cons Data10.step35 ?_
  refine panel_cons Data10.step36 ?_
  refine panel_cons Data10.step37 ?_
  refine panel_cons Data10.step38 ?_
  exact panel_last Data10.step39

theorem source11 : Spline (clearPrices Data11.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data11.m.task Data11.initial Data11.steps = true
  unfold Data11.steps
  refine panel_cons Data11.step00 ?_
  refine panel_cons Data11.step01 ?_
  refine panel_cons Data11.step02 ?_
  refine panel_cons Data11.step03 ?_
  refine panel_cons Data11.step04 ?_
  refine panel_cons Data11.step05 ?_
  refine panel_cons Data11.step06 ?_
  refine panel_cons Data11.step07 ?_
  refine panel_cons Data11.step08 ?_
  refine panel_cons Data11.step09 ?_
  refine panel_cons Data11.step10 ?_
  refine panel_cons Data11.step11 ?_
  refine panel_cons Data11.step12 ?_
  refine panel_cons Data11.step13 ?_
  refine panel_cons Data11.step14 ?_
  refine panel_cons Data11.step15 ?_
  refine panel_cons Data11.step16 ?_
  refine panel_cons Data11.step17 ?_
  refine panel_cons Data11.step18 ?_
  refine panel_cons Data11.step19 ?_
  refine panel_cons Data11.step20 ?_
  refine panel_cons Data11.step21 ?_
  refine panel_cons Data11.step22 ?_
  refine panel_cons Data11.step23 ?_
  refine panel_cons Data11.step24 ?_
  refine panel_cons Data11.step25 ?_
  refine panel_cons Data11.step26 ?_
  refine panel_cons Data11.step27 ?_
  refine panel_cons Data11.step28 ?_
  refine panel_cons Data11.step29 ?_
  refine panel_cons Data11.step30 ?_
  refine panel_cons Data11.step31 ?_
  refine panel_cons Data11.step32 ?_
  refine panel_cons Data11.step33 ?_
  refine panel_cons Data11.step34 ?_
  refine panel_cons Data11.step35 ?_
  refine panel_cons Data11.step36 ?_
  refine panel_cons Data11.step37 ?_
  refine panel_cons Data11.step38 ?_
  exact panel_last Data11.step39

theorem source12 : Spline (clearPrices Data12.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data12.m.task Data12.initial Data12.steps = true
  unfold Data12.steps
  refine panel_cons Data12.step00 ?_
  refine panel_cons Data12.step01 ?_
  refine panel_cons Data12.step02 ?_
  refine panel_cons Data12.step03 ?_
  refine panel_cons Data12.step04 ?_
  refine panel_cons Data12.step05 ?_
  refine panel_cons Data12.step06 ?_
  refine panel_cons Data12.step07 ?_
  refine panel_cons Data12.step08 ?_
  refine panel_cons Data12.step09 ?_
  refine panel_cons Data12.step10 ?_
  refine panel_cons Data12.step11 ?_
  refine panel_cons Data12.step12 ?_
  refine panel_cons Data12.step13 ?_
  refine panel_cons Data12.step14 ?_
  refine panel_cons Data12.step15 ?_
  refine panel_cons Data12.step16 ?_
  refine panel_cons Data12.step17 ?_
  refine panel_cons Data12.step18 ?_
  refine panel_cons Data12.step19 ?_
  refine panel_cons Data12.step20 ?_
  refine panel_cons Data12.step21 ?_
  refine panel_cons Data12.step22 ?_
  refine panel_cons Data12.step23 ?_
  refine panel_cons Data12.step24 ?_
  refine panel_cons Data12.step25 ?_
  refine panel_cons Data12.step26 ?_
  refine panel_cons Data12.step27 ?_
  refine panel_cons Data12.step28 ?_
  refine panel_cons Data12.step29 ?_
  refine panel_cons Data12.step30 ?_
  refine panel_cons Data12.step31 ?_
  refine panel_cons Data12.step32 ?_
  refine panel_cons Data12.step33 ?_
  refine panel_cons Data12.step34 ?_
  refine panel_cons Data12.step35 ?_
  refine panel_cons Data12.step36 ?_
  refine panel_cons Data12.step37 ?_
  refine panel_cons Data12.step38 ?_
  exact panel_last Data12.step39

theorem source13 : Spline (clearPrices Data13.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data13.m.task Data13.initial Data13.steps = true
  unfold Data13.steps
  refine panel_cons Data13.step00 ?_
  refine panel_cons Data13.step01 ?_
  refine panel_cons Data13.step02 ?_
  refine panel_cons Data13.step03 ?_
  refine panel_cons Data13.step04 ?_
  refine panel_cons Data13.step05 ?_
  refine panel_cons Data13.step06 ?_
  refine panel_cons Data13.step07 ?_
  refine panel_cons Data13.step08 ?_
  refine panel_cons Data13.step09 ?_
  refine panel_cons Data13.step10 ?_
  refine panel_cons Data13.step11 ?_
  refine panel_cons Data13.step12 ?_
  refine panel_cons Data13.step13 ?_
  refine panel_cons Data13.step14 ?_
  refine panel_cons Data13.step15 ?_
  refine panel_cons Data13.step16 ?_
  refine panel_cons Data13.step17 ?_
  refine panel_cons Data13.step18 ?_
  refine panel_cons Data13.step19 ?_
  refine panel_cons Data13.step20 ?_
  refine panel_cons Data13.step21 ?_
  refine panel_cons Data13.step22 ?_
  refine panel_cons Data13.step23 ?_
  refine panel_cons Data13.step24 ?_
  refine panel_cons Data13.step25 ?_
  refine panel_cons Data13.step26 ?_
  refine panel_cons Data13.step27 ?_
  refine panel_cons Data13.step28 ?_
  refine panel_cons Data13.step29 ?_
  refine panel_cons Data13.step30 ?_
  refine panel_cons Data13.step31 ?_
  refine panel_cons Data13.step32 ?_
  refine panel_cons Data13.step33 ?_
  refine panel_cons Data13.step34 ?_
  refine panel_cons Data13.step35 ?_
  refine panel_cons Data13.step36 ?_
  refine panel_cons Data13.step37 ?_
  refine panel_cons Data13.step38 ?_
  exact panel_last Data13.step39

theorem source14 : Spline (clearPrices Data14.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data14.m.task Data14.initial Data14.steps = true
  unfold Data14.steps
  refine panel_cons Data14.step00 ?_
  refine panel_cons Data14.step01 ?_
  refine panel_cons Data14.step02 ?_
  refine panel_cons Data14.step03 ?_
  refine panel_cons Data14.step04 ?_
  refine panel_cons Data14.step05 ?_
  refine panel_cons Data14.step06 ?_
  refine panel_cons Data14.step07 ?_
  refine panel_cons Data14.step08 ?_
  refine panel_cons Data14.step09 ?_
  refine panel_cons Data14.step10 ?_
  refine panel_cons Data14.step11 ?_
  refine panel_cons Data14.step12 ?_
  refine panel_cons Data14.step13 ?_
  refine panel_cons Data14.step14 ?_
  refine panel_cons Data14.step15 ?_
  refine panel_cons Data14.step16 ?_
  refine panel_cons Data14.step17 ?_
  refine panel_cons Data14.step18 ?_
  refine panel_cons Data14.step19 ?_
  refine panel_cons Data14.step20 ?_
  refine panel_cons Data14.step21 ?_
  refine panel_cons Data14.step22 ?_
  refine panel_cons Data14.step23 ?_
  refine panel_cons Data14.step24 ?_
  refine panel_cons Data14.step25 ?_
  refine panel_cons Data14.step26 ?_
  refine panel_cons Data14.step27 ?_
  refine panel_cons Data14.step28 ?_
  refine panel_cons Data14.step29 ?_
  refine panel_cons Data14.step30 ?_
  refine panel_cons Data14.step31 ?_
  refine panel_cons Data14.step32 ?_
  refine panel_cons Data14.step33 ?_
  refine panel_cons Data14.step34 ?_
  refine panel_cons Data14.step35 ?_
  refine panel_cons Data14.step36 ?_
  refine panel_cons Data14.step37 ?_
  refine panel_cons Data14.step38 ?_
  exact panel_last Data14.step39

theorem source15 : Spline (clearPrices Data15.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data15.m.task Data15.initial Data15.steps = true
  unfold Data15.steps
  refine panel_cons Data15.step00 ?_
  refine panel_cons Data15.step01 ?_
  refine panel_cons Data15.step02 ?_
  refine panel_cons Data15.step03 ?_
  refine panel_cons Data15.step04 ?_
  refine panel_cons Data15.step05 ?_
  refine panel_cons Data15.step06 ?_
  refine panel_cons Data15.step07 ?_
  refine panel_cons Data15.step08 ?_
  refine panel_cons Data15.step09 ?_
  refine panel_cons Data15.step10 ?_
  refine panel_cons Data15.step11 ?_
  refine panel_cons Data15.step12 ?_
  refine panel_cons Data15.step13 ?_
  refine panel_cons Data15.step14 ?_
  refine panel_cons Data15.step15 ?_
  refine panel_cons Data15.step16 ?_
  refine panel_cons Data15.step17 ?_
  refine panel_cons Data15.step18 ?_
  refine panel_cons Data15.step19 ?_
  refine panel_cons Data15.step20 ?_
  refine panel_cons Data15.step21 ?_
  refine panel_cons Data15.step22 ?_
  refine panel_cons Data15.step23 ?_
  refine panel_cons Data15.step24 ?_
  refine panel_cons Data15.step25 ?_
  refine panel_cons Data15.step26 ?_
  refine panel_cons Data15.step27 ?_
  refine panel_cons Data15.step28 ?_
  refine panel_cons Data15.step29 ?_
  refine panel_cons Data15.step30 ?_
  refine panel_cons Data15.step31 ?_
  refine panel_cons Data15.step32 ?_
  refine panel_cons Data15.step33 ?_
  refine panel_cons Data15.step34 ?_
  refine panel_cons Data15.step35 ?_
  refine panel_cons Data15.step36 ?_
  refine panel_cons Data15.step37 ?_
  refine panel_cons Data15.step38 ?_
  exact panel_last Data15.step39

theorem source16 : Spline (clearPrices Data16.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data16.m.task Data16.initial Data16.steps = true
  unfold Data16.steps
  refine panel_cons Data16.step00 ?_
  refine panel_cons Data16.step01 ?_
  refine panel_cons Data16.step02 ?_
  refine panel_cons Data16.step03 ?_
  refine panel_cons Data16.step04 ?_
  refine panel_cons Data16.step05 ?_
  refine panel_cons Data16.step06 ?_
  refine panel_cons Data16.step07 ?_
  refine panel_cons Data16.step08 ?_
  refine panel_cons Data16.step09 ?_
  refine panel_cons Data16.step10 ?_
  refine panel_cons Data16.step11 ?_
  refine panel_cons Data16.step12 ?_
  refine panel_cons Data16.step13 ?_
  refine panel_cons Data16.step14 ?_
  refine panel_cons Data16.step15 ?_
  refine panel_cons Data16.step16 ?_
  refine panel_cons Data16.step17 ?_
  refine panel_cons Data16.step18 ?_
  refine panel_cons Data16.step19 ?_
  refine panel_cons Data16.step20 ?_
  refine panel_cons Data16.step21 ?_
  refine panel_cons Data16.step22 ?_
  refine panel_cons Data16.step23 ?_
  refine panel_cons Data16.step24 ?_
  refine panel_cons Data16.step25 ?_
  refine panel_cons Data16.step26 ?_
  refine panel_cons Data16.step27 ?_
  refine panel_cons Data16.step28 ?_
  refine panel_cons Data16.step29 ?_
  refine panel_cons Data16.step30 ?_
  refine panel_cons Data16.step31 ?_
  refine panel_cons Data16.step32 ?_
  refine panel_cons Data16.step33 ?_
  refine panel_cons Data16.step34 ?_
  refine panel_cons Data16.step35 ?_
  refine panel_cons Data16.step36 ?_
  refine panel_cons Data16.step37 ?_
  refine panel_cons Data16.step38 ?_
  exact panel_last Data16.step39

theorem source17 : Spline (clearPrices Data17.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data17.m.task Data17.initial Data17.steps = true
  unfold Data17.steps
  refine panel_cons Data17.step00 ?_
  refine panel_cons Data17.step01 ?_
  refine panel_cons Data17.step02 ?_
  refine panel_cons Data17.step03 ?_
  refine panel_cons Data17.step04 ?_
  refine panel_cons Data17.step05 ?_
  refine panel_cons Data17.step06 ?_
  refine panel_cons Data17.step07 ?_
  refine panel_cons Data17.step08 ?_
  refine panel_cons Data17.step09 ?_
  refine panel_cons Data17.step10 ?_
  refine panel_cons Data17.step11 ?_
  refine panel_cons Data17.step12 ?_
  refine panel_cons Data17.step13 ?_
  refine panel_cons Data17.step14 ?_
  refine panel_cons Data17.step15 ?_
  refine panel_cons Data17.step16 ?_
  refine panel_cons Data17.step17 ?_
  refine panel_cons Data17.step18 ?_
  refine panel_cons Data17.step19 ?_
  refine panel_cons Data17.step20 ?_
  refine panel_cons Data17.step21 ?_
  refine panel_cons Data17.step22 ?_
  refine panel_cons Data17.step23 ?_
  refine panel_cons Data17.step24 ?_
  refine panel_cons Data17.step25 ?_
  refine panel_cons Data17.step26 ?_
  refine panel_cons Data17.step27 ?_
  refine panel_cons Data17.step28 ?_
  refine panel_cons Data17.step29 ?_
  refine panel_cons Data17.step30 ?_
  refine panel_cons Data17.step31 ?_
  refine panel_cons Data17.step32 ?_
  refine panel_cons Data17.step33 ?_
  refine panel_cons Data17.step34 ?_
  refine panel_cons Data17.step35 ?_
  refine panel_cons Data17.step36 ?_
  refine panel_cons Data17.step37 ?_
  refine panel_cons Data17.step38 ?_
  exact panel_last Data17.step39

theorem source18 : Spline (clearPrices Data18.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data18.m.task Data18.initial Data18.steps = true
  unfold Data18.steps
  refine panel_cons Data18.step00 ?_
  refine panel_cons Data18.step01 ?_
  refine panel_cons Data18.step02 ?_
  refine panel_cons Data18.step03 ?_
  refine panel_cons Data18.step04 ?_
  refine panel_cons Data18.step05 ?_
  refine panel_cons Data18.step06 ?_
  refine panel_cons Data18.step07 ?_
  refine panel_cons Data18.step08 ?_
  refine panel_cons Data18.step09 ?_
  refine panel_cons Data18.step10 ?_
  refine panel_cons Data18.step11 ?_
  refine panel_cons Data18.step12 ?_
  refine panel_cons Data18.step13 ?_
  refine panel_cons Data18.step14 ?_
  refine panel_cons Data18.step15 ?_
  refine panel_cons Data18.step16 ?_
  refine panel_cons Data18.step17 ?_
  refine panel_cons Data18.step18 ?_
  refine panel_cons Data18.step19 ?_
  refine panel_cons Data18.step20 ?_
  refine panel_cons Data18.step21 ?_
  refine panel_cons Data18.step22 ?_
  refine panel_cons Data18.step23 ?_
  refine panel_cons Data18.step24 ?_
  refine panel_cons Data18.step25 ?_
  refine panel_cons Data18.step26 ?_
  refine panel_cons Data18.step27 ?_
  refine panel_cons Data18.step28 ?_
  refine panel_cons Data18.step29 ?_
  refine panel_cons Data18.step30 ?_
  refine panel_cons Data18.step31 ?_
  refine panel_cons Data18.step32 ?_
  refine panel_cons Data18.step33 ?_
  exact panel_last Data18.step34

theorem source19 : Spline (clearPrices Data19.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data19.m.task Data19.initial Data19.steps = true
  unfold Data19.steps
  refine panel_cons Data19.step00 ?_
  refine panel_cons Data19.step01 ?_
  refine panel_cons Data19.step02 ?_
  refine panel_cons Data19.step03 ?_
  refine panel_cons Data19.step04 ?_
  refine panel_cons Data19.step05 ?_
  refine panel_cons Data19.step06 ?_
  refine panel_cons Data19.step07 ?_
  refine panel_cons Data19.step08 ?_
  refine panel_cons Data19.step09 ?_
  refine panel_cons Data19.step10 ?_
  refine panel_cons Data19.step11 ?_
  refine panel_cons Data19.step12 ?_
  refine panel_cons Data19.step13 ?_
  refine panel_cons Data19.step14 ?_
  refine panel_cons Data19.step15 ?_
  refine panel_cons Data19.step16 ?_
  refine panel_cons Data19.step17 ?_
  refine panel_cons Data19.step18 ?_
  refine panel_cons Data19.step19 ?_
  refine panel_cons Data19.step20 ?_
  refine panel_cons Data19.step21 ?_
  refine panel_cons Data19.step22 ?_
  refine panel_cons Data19.step23 ?_
  refine panel_cons Data19.step24 ?_
  refine panel_cons Data19.step25 ?_
  refine panel_cons Data19.step26 ?_
  refine panel_cons Data19.step27 ?_
  refine panel_cons Data19.step28 ?_
  refine panel_cons Data19.step29 ?_
  refine panel_cons Data19.step30 ?_
  refine panel_cons Data19.step31 ?_
  exact panel_last Data19.step32

theorem source20 : Spline (clearPrices Data20.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data20.m.task Data20.initial Data20.steps = true
  unfold Data20.steps
  refine panel_cons Data20.step00 ?_
  refine panel_cons Data20.step01 ?_
  refine panel_cons Data20.step02 ?_
  refine panel_cons Data20.step03 ?_
  refine panel_cons Data20.step04 ?_
  refine panel_cons Data20.step05 ?_
  refine panel_cons Data20.step06 ?_
  refine panel_cons Data20.step07 ?_
  refine panel_cons Data20.step08 ?_
  refine panel_cons Data20.step09 ?_
  refine panel_cons Data20.step10 ?_
  refine panel_cons Data20.step11 ?_
  refine panel_cons Data20.step12 ?_
  refine panel_cons Data20.step13 ?_
  refine panel_cons Data20.step14 ?_
  refine panel_cons Data20.step15 ?_
  refine panel_cons Data20.step16 ?_
  refine panel_cons Data20.step17 ?_
  refine panel_cons Data20.step18 ?_
  refine panel_cons Data20.step19 ?_
  refine panel_cons Data20.step20 ?_
  refine panel_cons Data20.step21 ?_
  refine panel_cons Data20.step22 ?_
  refine panel_cons Data20.step23 ?_
  refine panel_cons Data20.step24 ?_
  refine panel_cons Data20.step25 ?_
  refine panel_cons Data20.step26 ?_
  refine panel_cons Data20.step27 ?_
  refine panel_cons Data20.step28 ?_
  refine panel_cons Data20.step29 ?_
  refine panel_cons Data20.step30 ?_
  refine panel_cons Data20.step31 ?_
  refine panel_cons Data20.step32 ?_
  exact panel_last Data20.step33

theorem source21 : Spline (clearPrices Data21.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data21.m.task Data21.initial Data21.steps = true
  unfold Data21.steps
  refine panel_cons Data21.step00 ?_
  refine panel_cons Data21.step01 ?_
  refine panel_cons Data21.step02 ?_
  refine panel_cons Data21.step03 ?_
  refine panel_cons Data21.step04 ?_
  refine panel_cons Data21.step05 ?_
  refine panel_cons Data21.step06 ?_
  refine panel_cons Data21.step07 ?_
  refine panel_cons Data21.step08 ?_
  refine panel_cons Data21.step09 ?_
  refine panel_cons Data21.step10 ?_
  refine panel_cons Data21.step11 ?_
  refine panel_cons Data21.step12 ?_
  refine panel_cons Data21.step13 ?_
  refine panel_cons Data21.step14 ?_
  refine panel_cons Data21.step15 ?_
  refine panel_cons Data21.step16 ?_
  refine panel_cons Data21.step17 ?_
  refine panel_cons Data21.step18 ?_
  refine panel_cons Data21.step19 ?_
  refine panel_cons Data21.step20 ?_
  refine panel_cons Data21.step21 ?_
  refine panel_cons Data21.step22 ?_
  refine panel_cons Data21.step23 ?_
  refine panel_cons Data21.step24 ?_
  refine panel_cons Data21.step25 ?_
  refine panel_cons Data21.step26 ?_
  refine panel_cons Data21.step27 ?_
  refine panel_cons Data21.step28 ?_
  exact panel_last Data21.step29

theorem source22 : Spline (clearPrices Data22.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data22.m.task Data22.initial Data22.steps = true
  unfold Data22.steps
  refine panel_cons Data22.step00 ?_
  refine panel_cons Data22.step01 ?_
  refine panel_cons Data22.step02 ?_
  refine panel_cons Data22.step03 ?_
  refine panel_cons Data22.step04 ?_
  refine panel_cons Data22.step05 ?_
  refine panel_cons Data22.step06 ?_
  refine panel_cons Data22.step07 ?_
  refine panel_cons Data22.step08 ?_
  refine panel_cons Data22.step09 ?_
  refine panel_cons Data22.step10 ?_
  refine panel_cons Data22.step11 ?_
  refine panel_cons Data22.step12 ?_
  refine panel_cons Data22.step13 ?_
  refine panel_cons Data22.step14 ?_
  refine panel_cons Data22.step15 ?_
  refine panel_cons Data22.step16 ?_
  refine panel_cons Data22.step17 ?_
  refine panel_cons Data22.step18 ?_
  refine panel_cons Data22.step19 ?_
  refine panel_cons Data22.step20 ?_
  refine panel_cons Data22.step21 ?_
  refine panel_cons Data22.step22 ?_
  refine panel_cons Data22.step23 ?_
  refine panel_cons Data22.step24 ?_
  refine panel_cons Data22.step25 ?_
  refine panel_cons Data22.step26 ?_
  refine panel_cons Data22.step27 ?_
  exact panel_last Data22.step28

theorem source23 : Spline (clearPrices Data23.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data23.m.task Data23.initial Data23.steps = true
  unfold Data23.steps
  refine panel_cons Data23.step00 ?_
  refine panel_cons Data23.step01 ?_
  refine panel_cons Data23.step02 ?_
  refine panel_cons Data23.step03 ?_
  refine panel_cons Data23.step04 ?_
  refine panel_cons Data23.step05 ?_
  refine panel_cons Data23.step06 ?_
  refine panel_cons Data23.step07 ?_
  refine panel_cons Data23.step08 ?_
  refine panel_cons Data23.step09 ?_
  refine panel_cons Data23.step10 ?_
  refine panel_cons Data23.step11 ?_
  refine panel_cons Data23.step12 ?_
  refine panel_cons Data23.step13 ?_
  refine panel_cons Data23.step14 ?_
  refine panel_cons Data23.step15 ?_
  refine panel_cons Data23.step16 ?_
  refine panel_cons Data23.step17 ?_
  refine panel_cons Data23.step18 ?_
  refine panel_cons Data23.step19 ?_
  refine panel_cons Data23.step20 ?_
  refine panel_cons Data23.step21 ?_
  refine panel_cons Data23.step22 ?_
  refine panel_cons Data23.step23 ?_
  refine panel_cons Data23.step24 ?_
  refine panel_cons Data23.step25 ?_
  refine panel_cons Data23.step26 ?_
  exact panel_last Data23.step27

theorem source24 : Spline (clearPrices Data24.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data24.m.task Data24.initial Data24.steps = true
  unfold Data24.steps
  refine panel_cons Data24.step00 ?_
  refine panel_cons Data24.step01 ?_
  refine panel_cons Data24.step02 ?_
  refine panel_cons Data24.step03 ?_
  refine panel_cons Data24.step04 ?_
  refine panel_cons Data24.step05 ?_
  refine panel_cons Data24.step06 ?_
  refine panel_cons Data24.step07 ?_
  refine panel_cons Data24.step08 ?_
  refine panel_cons Data24.step09 ?_
  refine panel_cons Data24.step10 ?_
  refine panel_cons Data24.step11 ?_
  refine panel_cons Data24.step12 ?_
  refine panel_cons Data24.step13 ?_
  refine panel_cons Data24.step14 ?_
  refine panel_cons Data24.step15 ?_
  refine panel_cons Data24.step16 ?_
  refine panel_cons Data24.step17 ?_
  refine panel_cons Data24.step18 ?_
  refine panel_cons Data24.step19 ?_
  refine panel_cons Data24.step20 ?_
  refine panel_cons Data24.step21 ?_
  refine panel_cons Data24.step22 ?_
  refine panel_cons Data24.step23 ?_
  refine panel_cons Data24.step24 ?_
  refine panel_cons Data24.step25 ?_
  refine panel_cons Data24.step26 ?_
  exact panel_last Data24.step27

theorem source25 : Spline (clearPrices Data25.table) := by
  refine spline (by decide +kernel) ?_
  change Step.chain Data25.m.task Data25.initial Data25.steps = true
  unfold Data25.steps
  refine panel_cons Data25.step00 ?_
  refine panel_cons Data25.step01 ?_
  refine panel_cons Data25.step02 ?_
  refine panel_cons Data25.step03 ?_
  refine panel_cons Data25.step04 ?_
  refine panel_cons Data25.step05 ?_
  refine panel_cons Data25.step06 ?_
  refine panel_cons Data25.step07 ?_
  refine panel_cons Data25.step08 ?_
  refine panel_cons Data25.step09 ?_
  refine panel_cons Data25.step10 ?_
  refine panel_cons Data25.step11 ?_
  refine panel_cons Data25.step12 ?_
  refine panel_cons Data25.step13 ?_
  refine panel_cons Data25.step14 ?_
  refine panel_cons Data25.step15 ?_
  refine panel_cons Data25.step16 ?_
  refine panel_cons Data25.step17 ?_
  refine panel_cons Data25.step18 ?_
  refine panel_cons Data25.step19 ?_
  refine panel_cons Data25.step20 ?_
  refine panel_cons Data25.step21 ?_
  refine panel_cons Data25.step22 ?_
  refine panel_cons Data25.step23 ?_
  refine panel_cons Data25.step24 ?_
  refine panel_cons Data25.step25 ?_
  refine panel_cons Data25.step26 ?_
  exact panel_last Data25.step27

def z00 : Slower :=
  ⟨5, 5, 5900, 3, 5, 961, 7, 992312, 509, 447024, 999576, 447213, 202069, 909633, 24732⟩

theorem scalar00 : z00.ok Data00.m = true := by decide +kernel

private theorem rule00_ok : Covered 5 5 rule00 :=
  leaf (clearPrices Data00.table) z00 source00 scalar00

def z01 : Slower :=
  ⟨6, 6, 5100, 3, 5, 1121, 7, 991032, 589, 408008, 999412, 408248, 197953, 919187, 22598⟩

theorem scalar01 : z01.ok Data01.m = true := by decide +kernel

private theorem rule01_ok : Covered 6 6 rule01 :=
  leaf (clearPrices Data01.table) z01 source01 scalar01

private theorem node00_02_ok : Covered 5 6 node00_02 :=
  @join 5 5 6 rule00 rule01 rule00_ok rule01_ok

def z02 : Slower :=
  ⟨7, 7, 4700, 3, 5, 1221, 7, 990232, 639, 377683, 999256, 377964, 194718, 926404, 18310⟩

theorem scalar02 : z02.ok Data02.m = true := by decide +kernel

private theorem rule02_ok : Covered 7 7 rule02 :=
  leaf (clearPrices Data02.table) z02 source02 scalar02

def z03 : Slower :=
  ⟨8, 8, 4600, 3, 5, 1249, 7, 990008, 653, 353246, 999131, 353553, 192094, 932085, 17131⟩

theorem scalar03 : z03.ok Data03.m = true := by decide +kernel

private theorem rule03_ok : Covered 8 8 rule03 :=
  leaf (clearPrices Data03.table) z03 source03 scalar03

private theorem node02_04_ok : Covered 7 8 node02_04 :=
  @join 7 7 8 rule02 rule03 rule02_ok rule03_ok

private theorem node00_04_ok : Covered 5 8 node00_04 :=
  @join 5 6 8 node00_02 node02_04 node00_02_ok node02_04_ok

def z04 : Slower :=
  ⟨9, 9, 4600, 3, 5, 1249, 7, 990008, 653, 333007, 999023, 333333, 189907, 936698, 16151⟩

theorem scalar04 : z04.ok Data04.m = true := by decide +kernel

private theorem rule04_ok : Covered 9 9 rule04 :=
  leaf (clearPrices Data04.table) z04 source04 scalar04

def z05 : Slower :=
  ⟨10, 10, 5100, 4, 6, 1301, 7, 989592, 785, 315918, 999021, 316227, 188064, 940530, 15999⟩

theorem scalar05 : z05.ok Data05.m = true := by decide +kernel

private theorem rule05_ok : Covered 10 10 rule05 :=
  leaf (clearPrices Data05.table) z05 source05 scalar05

private theorem node04_06_ok : Covered 9 10 node04_06 :=
  @join 9 9 10 rule04 rule05 rule04_ok rule05_ok

def z06 : Slower :=
  ⟨11, 11, 4700, 4, 6, 1418, 7, 988656, 852, 301159, 998831, 301511, 186431, 943790, 13972⟩

theorem scalar06 : z06.ok Data05.m = true := by decide +kernel

private theorem rule06_ok : Covered 11 11 rule06 :=
  leaf (clearPrices Data05.table) z06 source05 scalar06

def z07 : Slower :=
  ⟨12, 12, 5200, 4, 6, 1275, 7, 989800, 770, 288342, 998848, 288675, 185047, 946582, 14018⟩

theorem scalar07 : z07.ok Data06.m = true := by decide +kernel

private theorem rule07_ok : Covered 12 12 rule07 :=
  leaf (clearPrices Data06.table) z07 source06 scalar07

def z08 : Slower :=
  ⟨13, 13, 5200, 4, 6, 1275, 7, 989800, 770, 277004, 998752, 277350, 183795, 949025, 12674⟩

theorem scalar08 : z08.ok Data06.m = true := by decide +kernel

private theorem rule08_ok : Covered 13 13 rule08 :=
  leaf (clearPrices Data06.table) z08 source06 scalar08

private theorem node07_09_ok : Covered 12 13 node07_09 :=
  @join 12 12 13 rule07 rule08 rule07_ok rule08_ok

private theorem node06_09_ok : Covered 11 13 node06_09 :=
  @join 11 11 13 rule06 node07_09 rule06_ok node07_09_ok

private theorem node04_09_ok : Covered 9 13 node04_09 :=
  @join 9 10 13 node04_06 node06_09 node04_06_ok node06_09_ok

private theorem node00_09_ok : Covered 5 13 node00_09 :=
  @join 5 8 13 node00_04 node04_09 node00_04_ok node04_09_ok

def z09 : Slower :=
  ⟨14, 14, 4800, 4, 6, 1387, 7, 988904, 834, 266872, 998544, 267261, 182650, 951185, 13027⟩

theorem scalar09 : z09.ok Data07.m = true := by decide +kernel

private theorem rule09_ok : Covered 14 14 rule09 :=
  leaf (clearPrices Data07.table) z09 source07 scalar09

def z10 : Slower :=
  ⟨15, 15, 4600, 4, 6, 1450, 7, 988400, 870, 257778, 998373, 258198, 181623, 953106, 11796⟩

theorem scalar10 : z10.ok Data07.m = true := by decide +kernel

private theorem rule10_ok : Covered 15 15 rule10 :=
  leaf (clearPrices Data07.table) z10 source07 scalar10

private theorem node09_11_ok : Covered 14 15 node09_11 :=
  @join 14 14 15 rule09 rule10 rule09_ok rule10_ok

def z11 : Slower :=
  ⟨16, 16, 4600, 4, 6, 1434, 7, 988528, 870, 249566, 998265, 250000, 180703, 954825, 12193⟩

theorem scalar11 : z11.ok Data08.m = true := by decide +kernel

private theorem rule11_ok : Covered 16 16 rule11 :=
  leaf (clearPrices Data08.table) z11 source08 scalar11

def z12 : Slower :=
  ⟨17, 17, 4900, 5, 7, 1545, 7, 987640, 1021, 242115, 998269, 242535, 179882, 956373, 11265⟩

theorem scalar12 : z12.ok Data08.m = true := by decide +kernel

private theorem rule12_ok : Covered 17 17 rule12 :=
  leaf (clearPrices Data08.table) z12 source08 scalar12

def z13 : Slower :=
  ⟨18, 18, 5000, 5, 7, 1512, 7, 987904, 1000, 235279, 998204, 235702, 179119, 957782, 10483⟩

theorem scalar13 : z13.ok Data08.m = true := by decide +kernel

private theorem rule13_ok : Covered 18 18 rule13 :=
  leaf (clearPrices Data08.table) z13 source08 scalar13

private theorem node12_14_ok : Covered 17 18 node12_14 :=
  @join 17 17 18 rule12 rule13 rule12_ok rule13_ok

private theorem node11_14_ok : Covered 16 18 node11_14 :=
  @join 16 16 18 rule11 node12_14 rule11_ok node12_14_ok

private theorem node09_14_ok : Covered 14 18 node09_14 :=
  @join 14 15 18 node09_11 node11_14 node09_11_ok node11_14_ok

def z14 : Slower :=
  ⟨19, 19, 4700, 5, 7, 1615, 7, 987080, 1064, 228953, 997984, 229415, 178380, 959077, 11238⟩

theorem scalar14 : z14.ok Data09.m = true := by decide +kernel

private theorem rule14_ok : Covered 19 19 rule14 :=
  leaf (clearPrices Data09.table) z14 source09 scalar14

def z15 : Slower :=
  ⟨20, 20, 4600, 5, 7, 1652, 7, 986784, 1087, 223122, 997833, 223606, 177709, 960264, 10443⟩

theorem scalar15 : z15.ok Data09.m = true := by decide +kernel

private theorem rule15_ok : Covered 20 20 rule15 :=
  leaf (clearPrices Data09.table) z15 source09 scalar15

private theorem node14_16_ok : Covered 19 20 node14_16 :=
  @join 19 19 20 rule14 rule15 rule14_ok rule15_ok

def z16 : Slower :=
  ⟨21, 21, 4500, 5, 7, 1690, 7, 986480, 1112, 217710, 997674, 218217, 177082, 961358, 9766⟩

theorem scalar16 : z16.ok Data09.m = true := by decide +kernel

private theorem rule16_ok : Covered 21 21 rule16 :=
  leaf (clearPrices Data09.table) z16 source09 scalar16

def z17 : Slower :=
  ⟨22, 22, 4500, 5, 7, 1690, 7, 986480, 1112, 212681, 997564, 213200, 176506, 962369, 9178⟩

theorem scalar17 : z17.ok Data09.m = true := by decide +kernel

private theorem rule17_ok : Covered 22 22 rule17 :=
  leaf (clearPrices Data09.table) z17 source09 scalar17

def z18 : Slower :=
  ⟨23, 24, 5000, 5, 7, 1496, 7, 988032, 1000, 203636, 997608, 204124, 175513, 964174, 10233⟩

theorem scalar18 : z18.ok Data10.m = true := by decide +kernel

private theorem rule18_ok : Covered 23 24 rule18 :=
  leaf (clearPrices Data10.table) z18 source10 scalar18

private theorem node17_19_ok : Covered 22 24 node17_19 :=
  @join 22 22 24 rule17 rule18 rule17_ok rule18_ok

private theorem node16_19_ok : Covered 21 24 node16_19 :=
  @join 21 21 24 rule16 node17_19 rule16_ok node17_19_ok

private theorem node14_19_ok : Covered 19 24 node14_19 :=
  @join 19 20 24 node14_16 node16_19 node14_16_ok node16_19_ok

private theorem node09_19_ok : Covered 14 24 node09_19 :=
  @join 14 18 24 node09_14 node14_19 node09_14_ok node14_19_ok

private theorem node00_19_ok : Covered 5 24 node00_19 :=
  @join 5 13 24 node00_09 node09_19 node00_09_ok node09_19_ok

def z19 : Slower :=
  ⟨25, 26, 5400, 6, 9, 1748, 7, 986016, 1112, 195645, 997601, 196116, 174622, 965754, 9050⟩

theorem scalar19 : z19.ok Data10.m = true := by decide +kernel

private theorem rule19_ok : Covered 25 26 rule19 :=
  leaf (clearPrices Data10.table) z19 source10 scalar19

def z20 : Slower :=
  ⟨27, 27, 4900, 6, 9, 1937, 7, 984504, 1225, 191922, 997256, 192450, 174145, 966486, 8146⟩

theorem scalar20 : z20.ok Data10.m = true := by decide +kernel

private theorem rule20_ok : Covered 27 27 rule20 :=
  leaf (clearPrices Data10.table) z20 source10 scalar20

private theorem node19_21_ok : Covered 25 27 node19_21 :=
  @join 25 26 27 rule19 rule20 rule19_ok rule20_ok

def z21 : Slower :=
  ⟨28, 29, 5200, 6, 9, 1820, 7, 985440, 1154, 185179, 997223, 185695, 173389, 967803, 9333⟩

theorem scalar21 : z21.ok Data11.m = true := by decide +kernel

private theorem rule21_ok : Covered 28 29 rule21 :=
  leaf (clearPrices Data11.table) z21 source11 scalar21

def z22 : Slower :=
  ⟨30, 31, 5000, 6, 9, 1896, 7, 984832, 1200, 179051, 996914, 179605, 172651, 968992, 8404⟩

theorem scalar22 : z22.ok Data11.m = true := by decide +kernel

private theorem rule22_ok : Covered 30 31 rule22 :=
  leaf (clearPrices Data11.table) z22 source11 scalar22

def z23 : Slower :=
  ⟨32, 33, 4900, 6, 9, 1937, 7, 984504, 1225, 173494, 996649, 174077, 171984, 970062, 7656⟩

theorem scalar23 : z23.ok Data11.m = true := by decide +kernel

private theorem rule23_ok : Covered 32 33 rule23 :=
  leaf (clearPrices Data11.table) z23 source11 scalar23

private theorem node22_24_ok : Covered 30 33 node22_24 :=
  @join 30 31 33 rule22 rule23 rule22_ok rule23_ok

private theorem node21_24_ok : Covered 28 33 node21_24 :=
  @join 28 29 33 rule21 node22_24 rule21_ok node22_24_ok

private theorem node19_24_ok : Covered 25 33 node19_24 :=
  @join 25 27 33 node19_21 node21_24 node19_21_ok node21_24_ok

def z24 : Slower :=
  ⟨34, 34, 4600, 6, 9, 2070, 7, 983440, 1305, 170868, 996324, 171498, 171633, 970566, 7056⟩

theorem scalar24 : z24.ok Data11.m = true := by decide +kernel

private theorem rule24_ok : Covered 34 34 rule24 :=
  leaf (clearPrices Data11.table) z24 source11 scalar24

def z25 : Slower :=
  ⟨35, 37, 5400, 7, 10, 1918, 7, 984656, 1297, 163838, 996591, 164398, 170892, 971906, 8385⟩

theorem scalar25 : z25.ok Data12.m = true := by decide +kernel

private theorem rule25_ok : Covered 35 37 rule25 :=
  leaf (clearPrices Data12.table) z25 source12 scalar25

private theorem node24_26_ok : Covered 34 37 node24_26 :=
  @join 34 34 37 rule24 rule25 rule24_ok rule25_ok

def z26 : Slower :=
  ⟨38, 40, 5100, 7, 10, 2037, 7, 983704, 1373, 157497, 996101, 158113, 170096, 973106, 7426⟩

theorem scalar26 : z26.ok Data12.m = true := by decide +kernel

private theorem rule26_ok : Covered 38 40 rule26 :=
  leaf (clearPrices Data12.table) z26 source12 scalar26

def z27 : Slower :=
  ⟨41, 43, 5100, 7, 10, 2037, 7, 983704, 1373, 151859, 995810, 152498, 169413, 974165, 6674⟩

theorem scalar27 : z27.ok Data12.m = true := by decide +kernel

private theorem rule27_ok : Covered 41 43 rule27 :=
  leaf (clearPrices Data12.table) z27 source12 scalar27

def z28 : Slower :=
  ⟨44, 45, 4900, 7, 10, 2125, 7, 983000, 1429, 148391, 995439, 149071, 168960, 974813, 6089⟩

theorem scalar28 : z28.ok Data12.m = true := by decide +kernel

private theorem rule28_ok : Covered 44 45 rule28 :=
  leaf (clearPrices Data12.table) z28 source12 scalar28

private theorem node27_29_ok : Covered 41 45 node27_29 :=
  @join 41 43 45 rule27 rule28 rule27_ok rule28_ok

private theorem node26_29_ok : Covered 38 45 node26_29 :=
  @join 38 40 45 rule26 node27_29 rule26_ok node27_29_ok

private theorem node24_29_ok : Covered 34 45 node24_29 :=
  @join 34 37 45 node24_26 node26_29 node24_26_ok node26_29_ok

private theorem node19_29_ok : Covered 25 45 node19_29 :=
  @join 25 33 45 node19_24 node24_29 node19_24_ok node24_29_ok

def z29 : Slower :=
  ⟨46, 50, 5900, 8, 12, 2068, 7, 983456, 1356, 140825, 995789, 141421, 168169, 976218, 7348⟩

theorem scalar29 : z29.ok Data13.m = true := by decide +kernel

private theorem rule29_ok : Covered 46 50 rule29 :=
  leaf (clearPrices Data13.table) z29 source13 scalar29

def z30 : Slower :=
  ⟨51, 55, 5700, 8, 12, 2145, 7, 982840, 1404, 134194, 995210, 134839, 167323, 977439, 6383⟩

theorem scalar30 : z30.ok Data13.m = true := by decide +kernel

private theorem rule30_ok : Covered 51 55 rule30 :=
  leaf (clearPrices Data13.table) z30 source13 scalar30

private theorem node29_31_ok : Covered 46 55 node29_31 :=
  @join 46 50 55 rule29 rule30 rule29_ok rule30_ok

def z31 : Slower :=
  ⟨56, 60, 5700, 8, 12, 2145, 7, 982840, 1404, 128425, 994778, 129099, 166599, 978493, 5670⟩

theorem scalar31 : z31.ok Data13.m = true := by decide +kernel

private theorem rule31_ok : Covered 56 60 rule31 :=
  leaf (clearPrices Data13.table) z31 source13 scalar31

def z32 : Slower :=
  ⟨61, 63, 5600, 8, 12, 2186, 7, 982512, 1429, 125285, 994422, 125988, 166185, 979063, 5134⟩

theorem scalar32 : z32.ok Data13.m = true := by decide +kernel

private theorem rule32_ok : Covered 61 63 rule32 :=
  leaf (clearPrices Data13.table) z32 source13 scalar32

def z33 : Slower :=
  ⟨64, 70, 6400, 9, 13, 2020, 7, 983840, 1407, 118874, 994575, 119522, 165486, 980221, 6296⟩

theorem scalar33 : z33.ok Data14.m = true := by decide +kernel

private theorem rule33_ok : Covered 64 70 rule33 :=
  leaf (clearPrices Data14.table) z33 source14 scalar33

private theorem node32_34_ok : Covered 61 70 node32_34 :=
  @join 61 63 70 rule32 rule33 rule32_ok rule33_ok

private theorem node31_34_ok : Covered 56 70 node31_34 :=
  @join 56 60 70 rule31 node32_34 rule31_ok node32_34_ok

private theorem node29_34_ok : Covered 46 70 node29_34 :=
  @join 46 55 70 node29_31 node31_34 node29_31_ok node31_34_ok

def z34 : Slower :=
  ⟨71, 77, 6100, 9, 13, 2128, 7, 982976, 1476, 113248, 993747, 113960, 164710, 981230, 5376⟩

theorem scalar34 : z34.ok Data14.m = true := by decide +kernel

private theorem rule34_ok : Covered 71 77 rule34 :=
  leaf (clearPrices Data14.table) z34 source14 scalar34

def z35 : Slower :=
  ⟨78, 84, 6400, 10, 14, 2176, 7, 982592, 1563, 108399, 993501, 109108, 164119, 982094, 4703⟩

theorem scalar35 : z35.ok Data14.m = true := by decide +kernel

private theorem rule35_ok : Covered 78 84 rule35 :=
  leaf (clearPrices Data14.table) z35 source14 scalar35

private theorem node34_36_ok : Covered 71 84 node34_36 :=
  @join 71 77 84 rule34 rule35 rule34_ok rule35_ok

def z36 : Slower :=
  ⟨85, 88, 6200, 10, 14, 2252, 7, 981984, 1613, 105851, 992977, 106600, 163743, 982545, 4210⟩

theorem scalar36 : z36.ok Data14.m = true := by decide +kernel

private theorem rule36_ok : Covered 85 88 rule36 :=
  leaf (clearPrices Data14.table) z36 source14 scalar36

def z37 : Slower :=
  ⟨89, 97, 6800, 10, 14, 2006, 7, 983952, 1471, 100818, 992943, 101534, 163168, 983433, 5378⟩

theorem scalar37 : z37.ok Data15.m = true := by decide +kernel

private theorem rule37_ok : Covered 89 97 rule37 :=
  leaf (clearPrices Data15.table) z37 source15 scalar37

def z38 : Slower :=
  ⟨98, 106, 7200, 11, 16, 2162, 7, 982704, 1528, 96421, 992719, 97128, 162632, 984204, 4680⟩

theorem scalar38 : z38.ok Data15.m = true := by decide +kernel

private theorem rule38_ok : Covered 98 106 rule38 :=
  leaf (clearPrices Data15.table) z38 source15 scalar38

private theorem node37_39_ok : Covered 89 106 node37_39 :=
  @join 89 97 106 rule37 rule38 rule37_ok rule38_ok

private theorem node36_39_ok : Covered 85 106 node36_39 :=
  @join 85 88 106 rule36 node37_39 rule36_ok node37_39_ok

private theorem node34_39_ok : Covered 71 106 node34_39 :=
  @join 71 84 106 node34_36 node36_39 node34_36_ok node36_39_ok

private theorem node29_39_ok : Covered 46 106 node29_39 :=
  @join 46 70 106 node29_34 node34_39 node29_34_ok node34_39_ok

private theorem node19_39_ok : Covered 25 106 node19_39 :=
  @join 25 45 106 node19_29 node29_39 node19_29_ok node29_39_ok

private theorem node00_39_ok : Covered 5 106 node00_39 :=
  @join 5 24 106 node00_19 node19_39 node00_19_ok node19_39_ok

def z39 : Slower :=
  ⟨107, 115, 7300, 11, 16, 2129, 7, 982968, 1507, 92524, 992215, 93250, 162107, 984884, 4155⟩

theorem scalar39 : z39.ok Data15.m = true := by decide +kernel

private theorem rule39_ok : Covered 107 115 rule39 :=
  leaf (clearPrices Data15.table) z39 source15 scalar39

def z40 : Slower :=
  ⟨116, 123, 7600, 12, 17, 2169, 7, 982648, 1579, 89446, 992004, 90166, 161721, 985419, 3757⟩

theorem scalar40 : z40.ok Data15.m = true := by decide +kernel

private theorem rule40_ok : Covered 116 123 rule40 :=
  leaf (clearPrices Data15.table) z40 source15 scalar40

private theorem node39_41_ok : Covered 107 123 node39_41 :=
  @join 107 115 123 rule39 rule40 rule39_ok rule40_ok

def z41 : Slower :=
  ⟨124, 136, 8300, 12, 17, 1937, 7, 984504, 1446, 85055, 991906, 85749, 161207, 986177, 4589⟩

theorem scalar41 : z41.ok Data16.m = true := by decide +kernel

private theorem rule41_ok : Covered 124 136 rule41 :=
  leaf (clearPrices Data16.table) z41 source16 scalar41

def z42 : Slower :=
  ⟨137, 149, 8800, 13, 19, 2041, 7, 983672, 1478, 81238, 991640, 81923, 160729, 986833, 3970⟩

theorem scalar42 : z42.ok Data16.m = true := by decide +kernel

private theorem rule42_ok : Covered 137 149 rule42 :=
  leaf (clearPrices Data16.table) z42 source16 scalar42

def z43 : Slower :=
  ⟨150, 162, 8900, 13, 19, 2016, 7, 983872, 1461, 77861, 991021, 78567, 160244, 987411, 3513⟩

theorem scalar43 : z43.ok Data16.m = true := by decide +kernel

private theorem rule43_ok : Covered 150 162 rule43 :=
  leaf (clearPrices Data16.table) z43 source16 scalar43

private theorem node42_44_ok : Covered 137 162 node42_44 :=
  @join 137 149 162 rule42 rule43 rule42_ok rule43_ok

private theorem node41_44_ok : Covered 124 162 node41_44 :=
  @join 124 136 162 rule41 node42_44 rule41_ok node42_44_ok

private theorem node39_44_ok : Covered 107 162 node39_44 :=
  @join 107 123 162 node39_41 node41_44 node39_41_ok node41_44_ok

def z44 : Slower :=
  ⟨163, 172, 9200, 14, 20, 2051, 7, 983592, 1522, 75546, 990781, 76249, 159941, 987805, 3170⟩

theorem scalar44 : z44.ok Data16.m = true := by decide +kernel

private theorem rule44_ok : Covered 163 172 rule44 :=
  leaf (clearPrices Data16.table) z44 source16 scalar44

def z45 : Slower :=
  ⟨173, 189, 10300, 14, 20, 1775, 7, 985800, 1360, 72080, 990949, 72739, 159573, 988393, 3912⟩

theorem scalar45 : z45.ok Data17.m = true := by decide +kernel

private theorem rule45_ok : Covered 173 189 rule45 :=
  leaf (clearPrices Data17.table) z45 source17 scalar45

private theorem node44_46_ok : Covered 163 189 node44_46 :=
  @join 163 172 189 rule44 rule45 rule44_ok rule45_ok

def z46 : Slower :=
  ⟨190, 206, 10500, 15, 21, 1832, 7, 985344, 1429, 68999, 990332, 69673, 159122, 988914, 3396⟩

theorem scalar46 : z46.ok Data17.m = true := by decide +kernel

private theorem rule46_ok : Covered 190 206 rule46 :=
  leaf (clearPrices Data17.table) z46 source17 scalar46

def z47 : Slower :=
  ⟨207, 223, 10600, 15, 21, 1812, 7, 985504, 1416, 66271, 989644, 66964, 158700, 989373, 3010⟩

theorem scalar47 : z47.ok Data17.m = true := by decide +kernel

private theorem rule47_ok : Covered 207 223 rule47 :=
  leaf (clearPrices Data17.table) z47 source17 scalar47

def z48 : Slower :=
  ⟨224, 240, 11400, 16, 23, 1842, 7, 985264, 1404, 63880, 989637, 64549, 158426, 989774, 2714⟩

theorem scalar48 : z48.ok Data17.m = true := by decide +kernel

private theorem rule48_ok : Covered 224 240 rule48 :=
  leaf (clearPrices Data17.table) z48 source17 scalar48

private theorem node47_49_ok : Covered 207 240 node47_49 :=
  @join 207 223 240 rule47 rule48 rule47_ok rule48_ok

private theorem node46_49_ok : Covered 190 240 node46_49 :=
  @join 190 206 240 rule46 node47_49 rule46_ok node47_49_ok

private theorem node44_49_ok : Covered 163 240 node44_49 :=
  @join 163 189 240 node44_46 node46_49 node44_46_ok node46_49_ok

private theorem node39_49_ok : Covered 107 240 node39_49 :=
  @join 107 162 240 node39_44 node44_49 node39_44_ok node44_49_ok

def z49 : Slower :=
  ⟨241, 266, 13500, 17, 24, 1540, 7, 987680, 1260, 60718, 990291, 61313, 158170, 990303, 3317⟩

theorem scalar49 : z49.ok Data18.m = true := by decide +kernel

private theorem rule49_ok : Covered 241 266 rule49 :=
  leaf (clearPrices Data18.table) z49 source18 scalar49

def z50 : Slower :=
  ⟨267, 292, 13800, 18, 25, 1573, 7, 987416, 1305, 57911, 989585, 58520, 157736, 990770, 2848⟩

theorem scalar50 : z50.ok Data18.m = true := by decide +kernel

private theorem rule50_ok : Covered 267 292 rule50 :=
  leaf (clearPrices Data18.table) z50 source18 scalar50

private theorem node49_51_ok : Covered 241 292 node49_51 :=
  @join 241 266 292 rule49 rule50 rule49_ok rule50_ok

def z51 : Slower :=
  ⟨293, 318, 14100, 18, 25, 1532, 7, 987744, 1277, 55455, 988910, 56077, 157348, 991177, 2505⟩

theorem scalar51 : z51.ok Data18.m = true := by decide +kernel

private theorem rule51_ok : Covered 293 318 rule51 :=
  leaf (clearPrices Data18.table) z51 source18 scalar51

def z52 : Slower :=
  ⟨319, 343, 14800, 19, 26, 1513, 7, 987896, 1284, 53379, 988609, 53994, 157062, 991520, 2248⟩

theorem scalar52 : z52.ok Data18.m = true := by decide +kernel

private theorem rule52_ok : Covered 319 343 rule52 :=
  leaf (clearPrices Data18.table) z52 source18 scalar52

def z53 : Slower :=
  ⟨344, 379, 17200, 20, 28, 1311, 7, 989512, 1163, 50809, 989161, 51366, 156856, 991943, 2789⟩

theorem scalar53 : z53.ok Data19.m = true := by decide +kernel

private theorem rule53_ok : Covered 344 379 rule53 :=
  leaf (clearPrices Data19.table) z53 source19 scalar53

private theorem node52_54_ok : Covered 319 379 node52_54 :=
  @join 319 343 379 rule52 rule53 rule52_ok rule53_ok

private theorem node51_54_ok : Covered 293 379 node51_54 :=
  @join 293 318 379 rule51 node52_54 rule51_ok node52_54_ok

private theorem node49_54_ok : Covered 241 379 node49_54 :=
  @join 241 292 379 node49_51 node51_54 node49_51_ok node51_54_ok

def z54 : Slower :=
  ⟨380, 415, 17900, 21, 30, 1356, 7, 989152, 1174, 48528, 988605, 49088, 156506, 992318, 2391⟩

theorem scalar54 : z54.ok Data19.m = true := by decide +kernel

private theorem rule54_ok : Covered 380 415 rule54 :=
  leaf (clearPrices Data19.table) z54 source19 scalar54

def z55 : Slower :=
  ⟨416, 451, 18600, 22, 31, 1345, 7, 989240, 1183, 46527, 988092, 47088, 156196, 992646, 2100⟩

theorem scalar55 : z55.ok Data19.m = true := by decide +kernel

private theorem rule55_ok : Covered 416 451 rule55 :=
  leaf (clearPrices Data19.table) z55 source19 scalar55

private theorem node54_56_ok : Covered 380 451 node54_56 :=
  @join 380 415 451 rule54 rule55 rule54_ok rule55_ok

def z56 : Slower :=
  ⟨452, 485, 19400, 23, 32, 1326, 7, 989392, 1186, 44850, 987729, 45407, 155946, 992919, 1881⟩

theorem scalar56 : z56.ok Data19.m = true := by decide +kernel

private theorem rule56_ok : Covered 452 485 rule56 :=
  leaf (clearPrices Data19.table) z56 source19 scalar56

def z57 : Slower :=
  ⟨486, 537, 21300, 24, 34, 1204, 7, 990368, 1127, 42619, 987627, 43153, 155675, 993283, 2360⟩

theorem scalar57 : z57.ok Data20.m = true := by decide +kernel

private theorem rule57_ok : Covered 486 537 rule57 :=
  leaf (clearPrices Data20.table) z57 source20 scalar57

def z58 : Slower :=
  ⟨538, 589, 21900, 25, 35, 1204, 7, 990368, 1142, 40661, 986817, 41204, 155323, 993601, 2019⟩

theorem scalar58 : z58.ok Data20.m = true := by decide +kernel

private theorem rule58_ok : Covered 538 589 rule58 :=
  leaf (clearPrices Data20.table) z58 source20 scalar58

private theorem node57_59_ok : Covered 486 589 node57_59 :=
  @join 486 537 589 rule57 rule58 rule57_ok rule58_ok

private theorem node56_59_ok : Covered 452 589 node56_59 :=
  @join 452 485 589 rule56 node57_59 rule56_ok node57_59_ok

private theorem node54_59_ok : Covered 380 589 node54_59 :=
  @join 380 451 589 node54_56 node56_59 node54_56_ok node56_59_ok

private theorem node49_59_ok : Covered 241 589 node49_59 :=
  @join 241 379 589 node49_54 node54_59 node49_54_ok node54_59_ok

private theorem node39_59_ok : Covered 107 589 node39_59 :=
  @join 107 240 589 node39_49 node49_59 node39_49_ok node49_59_ok

def z59 : Slower :=
  ⟨590, 641, 22900, 26, 36, 1176, 7, 990592, 1136, 38956, 986291, 39497, 155044, 993877, 1771⟩

theorem scalar59 : z59.ok Data20.m = true := by decide +kernel

private theorem rule59_ok : Covered 590 641 rule59 :=
  leaf (clearPrices Data20.table) z59 source20 scalar59

def z60 : Slower :=
  ⟨642, 690, 24200, 27, 38, 1172, 7, 990624, 1116, 37537, 986041, 38069, 154843, 994106, 1587⟩

theorem scalar60 : z60.ok Data20.m = true := by decide +kernel

private theorem rule60_ok : Covered 642 690 rule60 :=
  leaf (clearPrices Data20.table) z60 source20 scalar60

private theorem node59_61_ok : Covered 590 690 node59_61 :=
  @join 590 641 690 rule59 rule60 rule59_ok rule60_ok

def z61 : Slower :=
  ⟨691, 764, 26900, 28, 39, 967, 7, 992264, 1041, 35675, 986094, 36178, 154638, 994406, 1985⟩

theorem scalar61 : z61.ok Data21.m = true := by decide +kernel

private theorem rule61_ok : Covered 691 764 rule61 :=
  leaf (clearPrices Data21.table) z61 source21 scalar61

def z62 : Slower :=
  ⟨765, 838, 27700, 29, 40, 961, 7, 992312, 1047, 34033, 985208, 34544, 154310, 994670, 1682⟩

theorem scalar62 : z62.ok Data21.m = true := by decide +kernel

private theorem rule62_ok : Covered 765 838 rule62 :=
  leaf (clearPrices Data21.table) z62 source21 scalar62

def z63 : Slower :=
  ⟨839, 912, 29600, 31, 43, 967, 7, 992264, 1048, 32614, 984941, 33113, 154106, 994898, 1465⟩

theorem scalar63 : z63.ok Data21.m = true := by decide +kernel

private theorem rule63_ok : Covered 839 912 rule63 :=
  leaf (clearPrices Data21.table) z63 source21 scalar63

private theorem node62_64_ok : Covered 765 912 node62_64 :=
  @join 765 838 912 rule62 rule63 rule62_ok rule63_ok

private theorem node61_64_ok : Covered 691 912 node61_64 :=
  @join 691 764 912 rule61 node62_64 rule61_ok node62_64_ok

private theorem node59_64_ok : Covered 590 912 node59_64 :=
  @join 590 690 912 node59_61 node61_64 node59_61_ok node61_64_ok

def z64 : Slower :=
  ⟨913, 985, 32000, 32, 44, 887, 8, 992017, 1000, 31383, 984955, 31862, 153967, 995095, 1298⟩

theorem scalar64 : z64.ok Data21.m = true := by decide +kernel

private theorem rule64_ok : Covered 913 985 rule64 :=
  leaf (clearPrices Data21.table) z64 source21 scalar64

def z65 : Slower :=
  ⟨986, 1082, 33400, 33, 46, 792, 8, 992872, 989, 29920, 984185, 30400, 153679, 995329, 1655⟩

theorem scalar65 : z65.ok Data22.m = true := by decide +kernel

private theorem rule65_ok : Covered 986 1082 rule65 :=
  leaf (clearPrices Data22.table) z65 source22 scalar65

private theorem node64_66_ok : Covered 913 1082 node64_66 :=
  @join 913 985 1082 rule64 rule65 rule64_ok rule65_ok

def z66 : Slower :=
  ⟨1083, 1179, 35000, 35, 48, 784, 8, 992944, 1000, 28645, 983571, 29123, 153437, 995532, 1436⟩

theorem scalar66 : z66.ok Data22.m = true := by decide +kernel

private theorem rule66_ok : Covered 1083 1179 rule66 :=
  leaf (clearPrices Data22.table) z66 source22 scalar66

def z67 : Slower :=
  ⟨1180, 1276, 37000, 36, 50, 763, 8, 993133, 973, 27524, 983190, 27994, 153249, 995710, 1272⟩

theorem scalar67 : z67.ok Data22.m = true := by decide +kernel

private theorem rule67_ok : Covered 1180 1276 rule67 :=
  leaf (clearPrices Data22.table) z67 source22 scalar67

def z68 : Slower :=
  ⟨1277, 1370, 39000, 38, 52, 743, 8, 993313, 975, 26554, 982885, 27017, 153091, 995864, 1148⟩

theorem scalar68 : z68.ok Data22.m = true := by decide +kernel

private theorem rule68_ok : Covered 1277 1370 rule68 :=
  leaf (clearPrices Data22.table) z68 source22 scalar68

private theorem node67_69_ok : Covered 1180 1370 node67_69 :=
  @join 1180 1276 1370 rule67 rule68 rule67_ok rule68_ok

private theorem node66_69_ok : Covered 1083 1370 node66_69 :=
  @join 1083 1179 1370 rule66 node67_69 rule66_ok node67_69_ok

private theorem node64_69_ok : Covered 913 1370 node64_69 :=
  @join 913 1082 1370 node64_66 node66_69 node64_66_ok node66_69_ok

private theorem node59_69_ok : Covered 590 1370 node59_69 :=
  @join 590 912 1370 node59_64 node64_69 node59_64_ok node64_69_ok

def z69 : Slower :=
  ⟨1371, 1483, 41500, 39, 54, 630, 8, 994330, 940, 25515, 982597, 25967, 152927, 996029, 1401⟩

theorem scalar69 : z69.ok Data23.m = true := by decide +kernel

private theorem rule69_ok : Covered 1371 1483 rule69 :=
  leaf (clearPrices Data23.table) z69 source23 scalar69

def z70 : Slower :=
  ⟨1484, 1596, 43100, 40, 55, 604, 8, 994564, 929, 24580, 981983, 25031, 152724, 996178, 1239⟩

theorem scalar70 : z70.ok Data23.m = true := by decide +kernel

private theorem rule70_ok : Covered 1484 1596 rule70 :=
  leaf (clearPrices Data23.table) z70 source23 scalar70

private theorem node69_71_ok : Covered 1371 1596 node69_71 :=
  @join 1371 1483 1596 rule69 rule70 rule69_ok rule70_ok

def z71 : Slower :=
  ⟨1597, 1709, 45500, 42, 58, 601, 8, 994591, 924, 23747, 981732, 24189, 152590, 996310, 1115⟩

theorem scalar71 : z71.ok Data23.m = true := by decide +kernel

private theorem rule71_ok : Covered 1597 1709 rule71 :=
  leaf (clearPrices Data23.table) z71 source23 scalar71

def z72 : Slower :=
  ⟨1710, 1820, 47500, 43, 59, 568, 8, 994888, 906, 23003, 981375, 23440, 152449, 996427, 1016⟩

theorem scalar72 : z72.ok Data23.m = true := by decide +kernel

private theorem rule72_ok : Covered 1710 1820 rule72 :=
  leaf (clearPrices Data23.table) z72 source23 scalar72

def z73 : Slower :=
  ⟨1821, 1953, 48600, 45, 62, 505, 8, 995455, 926, 22186, 980493, 22628, 152218, 996556, 1215⟩

theorem scalar73 : z73.ok Data24.m = true := by decide +kernel

private theorem rule73_ok : Covered 1821 1953 rule73 :=
  leaf (clearPrices Data24.table) z73 source24 scalar73

private theorem node72_74_ok : Covered 1710 1953 node72_74 :=
  @join 1710 1820 1953 rule72 rule73 rule72_ok rule73_ok

private theorem node71_74_ok : Covered 1597 1953 node71_74 :=
  @join 1597 1709 1953 rule71 node72_74 rule71_ok node72_74_ok

private theorem node69_74_ok : Covered 1371 1953 node69_74 :=
  @join 1371 1596 1953 node69_71 node71_74 node69_71_ok node71_74_ok

def z74 : Slower :=
  ⟨1954, 2086, 50500, 46, 63, 476, 8, 995716, 911, 21456, 979965, 21894, 152053, 996671, 1084⟩

theorem scalar74 : z74.ok Data24.m = true := by decide +kernel

private theorem rule74_ok : Covered 1954 2086 rule74 :=
  leaf (clearPrices Data24.table) z74 source24 scalar74

def z75 : Slower :=
  ⟨2087, 2219, 53100, 48, 66, 470, 8, 995770, 904, 20798, 979738, 21228, 151942, 996775, 982⟩

theorem scalar75 : z75.ok Data24.m = true := by decide +kernel

private theorem rule75_ok : Covered 2087 2219 rule75 :=
  leaf (clearPrices Data24.table) z75 source24 scalar75

private theorem node74_76_ok : Covered 1954 2219 node74_76 :=
  @join 1954 2086 2219 rule74 rule75 rule74_ok rule75_ok

def z76 : Slower :=
  ⟨2220, 2350, 55200, 49, 67, 440, 8, 996040, 888, 20202, 979370, 20628, 151817, 996869, 899⟩

theorem scalar76 : z76.ok Data24.m = true := by decide +kernel

private theorem rule76_ok : Covered 2220 2350 rule76 :=
  leaf (clearPrices Data24.table) z76 source24 scalar76

def z77 : Slower :=
  ⟨2351, 2485, 54000, 50, 69, 425, 8, 996175, 926, 19614, 977755, 20060, 151500, 996961, 1073⟩

theorem scalar77 : z77.ok Data25.m = true := by decide +kernel

private theorem rule77_ok : Covered 2351 2485 rule77 :=
  leaf (clearPrices Data25.table) z77 source25 scalar77

def z78 : Slower :=
  ⟨2486, 2616, 56000, 52, 71, 414, 8, 996274, 929, 19110, 977430, 19551, 151392, 997041, 977⟩

theorem scalar78 : z78.ok Data25.m = true := by decide +kernel

private theorem rule78_ok : Covered 2486 2616 rule78 :=
  leaf (clearPrices Data25.table) z78 source25 scalar78

private theorem node77_79_ok : Covered 2351 2616 node77_79 :=
  @join 2351 2485 2616 rule77 rule78 rule77_ok rule78_ok

private theorem node76_79_ok : Covered 2220 2616 node76_79 :=
  @join 2220 2350 2616 rule76 node77_79 rule76_ok node77_79_ok

private theorem node74_79_ok : Covered 1954 2616 node74_79 :=
  @join 1954 2219 2616 node74_76 node76_79 node74_76_ok node76_79_ok

private theorem node69_79_ok : Covered 1371 2616 node69_79 :=
  @join 1371 1953 2616 node69_74 node74_79 node69_74_ok node74_79_ok

private theorem node59_79_ok : Covered 590 2616 node59_79 :=
  @join 590 1370 2616 node59_69 node69_79 node59_69_ok node69_79_ok

private theorem node39_79_ok : Covered 107 2616 node39_79 :=
  @join 107 589 2616 node39_59 node59_79 node39_59_ok node59_79_ok

private theorem node00_79_ok : Covered 5 2616 node00_79 :=
  @join 5 106 2616 node00_39 node39_79 node00_39_ok node39_79_ok

theorem certified : Covered 5 2616 budget := node00_79_ok

end Prophet58.Dilation
