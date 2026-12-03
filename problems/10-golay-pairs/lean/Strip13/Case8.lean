import StripIntervals

namespace Strip13Case8
open StripPruning StripThirteen

-- Active word counts: [6561, 129, 1]. Each interval is proved by kernel reduction.
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 7000

private def s0 : Round := ⟨0x1c0fe03f00c0000000000000000000807e03f81fc0fe07f01f8060000000000000000000000201f80fe07f03f80fc0300000000000000000000000000807e03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0180000000000000000000000000403f01fc0fe03f01f8060000000000000000000000201f80fe07f03f81fc07e018000000000000000000100fc07f03f81fc0fe03f00c0000000000000000000807e03f81fc0f,
  0x24a4000000696800000052500034a4000000296800000052d00034a4000000696800125252500034b400000000000000000000000000000000000000000000049494b4000d2d0000001a5a0006949494000d2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000009292968001a5a00000034b4000d292928001a5a00000000000000000000000000000000000000000000024a4a4a000696800000052d00034a4000000696800000052d00024a4000000696800000052500034a400000000000000000000000000000000000000000000049494b4000d2d0000001a5a0006949494000d2d,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1440011400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051400450000100000000000000000000000000000000000000290000000000000000000000000000000000000000000820002800000020800000000000000000000000020800820000000a2002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000005100045000000000000000000000000000000000000000000000000000000000000000000010400000000000510000000000000000000000000000000000000100000400000000000000000000000028000000000000240000000000000000000000000a00000004100009000000000000000000000000000000000000000000000000000000000000000004800000000000028000000000000000000000000128000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000029000000000000000000000000028000000000000240000000000000000000000000000000000000000000000000000000000000000120001040000000a0000000000000000000000000480000000000002800000000000000000000000040000100000000000000000000000000000000000001140000000000041000000000000000000000000000000000000000000000000000000000000000000014400114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208008a000000082002080000000000000000000000002080000002800082000000000000000000000000000000000000000000128000000000000000000000000000000000000010000144005140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005100045000000000000000000000000000⟩
private def p0 := tests (eLabel 1 (-1)) (fLabel 1 (-1) 5) (2^6561-1) s0
private theorem b0_0 : segment p0 0 81=true := by decide +kernel
private theorem b0_81 : segment p0 81 81=true := by decide +kernel
private theorem b0_162 : segment p0 162 81=true := by decide +kernel
private theorem b0_243 : segment p0 243 81=true := by decide +kernel
private theorem b0_324 : segment p0 324 81=true := by decide +kernel
private theorem b0_405 : segment p0 405 81=true := by decide +kernel
private theorem b0_486 : segment p0 486 81=true := by decide +kernel
private theorem b0_567 : segment p0 567 81=true := by decide +kernel
private theorem b0_648 : segment p0 648 81=true := by decide +kernel
private theorem b0_729 : segment p0 729 81=true := by decide +kernel
private theorem b0_810 : segment p0 810 81=true := by decide +kernel
private theorem b0_891 : segment p0 891 81=true := by decide +kernel
private theorem b0_972 : segment p0 972 81=true := by decide +kernel
private theorem b0_1053 : segment p0 1053 81=true := by decide +kernel
private theorem b0_1134 : segment p0 1134 81=true := by decide +kernel
private theorem b0_1215 : segment p0 1215 81=true := by decide +kernel
private theorem b0_1296 : segment p0 1296 81=true := by decide +kernel
private theorem b0_1377 : segment p0 1377 81=true := by decide +kernel
private theorem b0_1458 : segment p0 1458 81=true := by decide +kernel
private theorem b0_1539 : segment p0 1539 81=true := by decide +kernel
private theorem b0_1620 : segment p0 1620 81=true := by decide +kernel
private theorem b0_1701 : segment p0 1701 81=true := by decide +kernel
private theorem b0_1782 : segment p0 1782 81=true := by decide +kernel
private theorem b0_1863 : segment p0 1863 81=true := by decide +kernel
private theorem b0_1944 : segment p0 1944 81=true := by decide +kernel
private theorem b0_2025 : segment p0 2025 81=true := by decide +kernel
private theorem b0_2106 : segment p0 2106 81=true := by decide +kernel
private theorem b0_2187 : segment p0 2187 81=true := by decide +kernel
private theorem b0_2268 : segment p0 2268 81=true := by decide +kernel
private theorem b0_2349 : segment p0 2349 81=true := by decide +kernel
private theorem b0_2430 : segment p0 2430 81=true := by decide +kernel
private theorem b0_2511 : segment p0 2511 81=true := by decide +kernel
private theorem b0_2592 : segment p0 2592 81=true := by decide +kernel
private theorem b0_2673 : segment p0 2673 81=true := by decide +kernel
private theorem b0_2754 : segment p0 2754 81=true := by decide +kernel
private theorem b0_2835 : segment p0 2835 81=true := by decide +kernel
private theorem b0_2916 : segment p0 2916 81=true := by decide +kernel
private theorem b0_2997 : segment p0 2997 81=true := by decide +kernel
private theorem b0_3078 : segment p0 3078 81=true := by decide +kernel
private theorem b0_3159 : segment p0 3159 81=true := by decide +kernel
private theorem b0_3240 : segment p0 3240 81=true := by decide +kernel
private theorem b0_3321 : segment p0 3321 81=true := by decide +kernel
private theorem b0_3402 : segment p0 3402 81=true := by decide +kernel
private theorem b0_3483 : segment p0 3483 81=true := by decide +kernel
private theorem b0_3564 : segment p0 3564 81=true := by decide +kernel
private theorem b0_3645 : segment p0 3645 81=true := by decide +kernel
private theorem b0_3726 : segment p0 3726 81=true := by decide +kernel
private theorem b0_3807 : segment p0 3807 81=true := by decide +kernel
private theorem b0_3888 : segment p0 3888 81=true := by decide +kernel
private theorem b0_3969 : segment p0 3969 81=true := by decide +kernel
private theorem b0_4050 : segment p0 4050 81=true := by decide +kernel
private theorem b0_4131 : segment p0 4131 81=true := by decide +kernel
private theorem b0_4212 : segment p0 4212 81=true := by decide +kernel
private theorem b0_4293 : segment p0 4293 81=true := by decide +kernel
private theorem b0_4374 : segment p0 4374 81=true := by decide +kernel
private theorem b0_4455 : segment p0 4455 81=true := by decide +kernel
private theorem b0_4536 : segment p0 4536 81=true := by decide +kernel
private theorem b0_4617 : segment p0 4617 81=true := by decide +kernel
private theorem b0_4698 : segment p0 4698 81=true := by decide +kernel
private theorem b0_4779 : segment p0 4779 81=true := by decide +kernel
private theorem b0_4860 : segment p0 4860 81=true := by decide +kernel
private theorem b0_4941 : segment p0 4941 81=true := by decide +kernel
private theorem b0_5022 : segment p0 5022 81=true := by decide +kernel
private theorem b0_5103 : segment p0 5103 81=true := by decide +kernel
private theorem b0_5184 : segment p0 5184 81=true := by decide +kernel
private theorem b0_5265 : segment p0 5265 81=true := by decide +kernel
private theorem b0_5346 : segment p0 5346 81=true := by decide +kernel
private theorem b0_5427 : segment p0 5427 81=true := by decide +kernel
private theorem b0_5508 : segment p0 5508 81=true := by decide +kernel
private theorem b0_5589 : segment p0 5589 81=true := by decide +kernel
private theorem b0_5670 : segment p0 5670 81=true := by decide +kernel
private theorem b0_5751 : segment p0 5751 81=true := by decide +kernel
private theorem b0_5832 : segment p0 5832 81=true := by decide +kernel
private theorem b0_5913 : segment p0 5913 81=true := by decide +kernel
private theorem b0_5994 : segment p0 5994 81=true := by decide +kernel
private theorem b0_6075 : segment p0 6075 81=true := by decide +kernel
private theorem b0_6156 : segment p0 6156 81=true := by decide +kernel
private theorem b0_6237 : segment p0 6237 81=true := by decide +kernel
private theorem b0_6318 : segment p0 6318 81=true := by decide +kernel
private theorem b0_6399 : segment p0 6399 81=true := by decide +kernel
private theorem b0_6480 : segment p0 6480 81=true := by decide +kernel
private theorem round0 : StripPruning.checked (eLabel 1 (-1)) (fLabel 1 (-1) 5) (2^6561-1) s0=true :=
  checked_segments (by decide +kernel) (@join p0 0 3240 3321 (@join p0 0 1620 1620 (@join p0 0 810 810 (@join p0 0 405 405 (@join p0 0 162 243 (@join p0 0 81 81 b0_0 b0_81) (@join p0 162 81 162 b0_162 (@join p0 243 81 81 b0_243 b0_324))) (@join p0 405 162 243 (@join p0 405 81 81 b0_405 b0_486) (@join p0 567 81 162 b0_567 (@join p0 648 81 81 b0_648 b0_729)))) (@join p0 810 405 405 (@join p0 810 162 243 (@join p0 810 81 81 b0_810 b0_891) (@join p0 972 81 162 b0_972 (@join p0 1053 81 81 b0_1053 b0_1134))) (@join p0 1215 162 243 (@join p0 1215 81 81 b0_1215 b0_1296) (@join p0 1377 81 162 b0_1377 (@join p0 1458 81 81 b0_1458 b0_1539))))) (@join p0 1620 810 810 (@join p0 1620 405 405 (@join p0 1620 162 243 (@join p0 1620 81 81 b0_1620 b0_1701) (@join p0 1782 81 162 b0_1782 (@join p0 1863 81 81 b0_1863 b0_1944))) (@join p0 2025 162 243 (@join p0 2025 81 81 b0_2025 b0_2106) (@join p0 2187 81 162 b0_2187 (@join p0 2268 81 81 b0_2268 b0_2349)))) (@join p0 2430 405 405 (@join p0 2430 162 243 (@join p0 2430 81 81 b0_2430 b0_2511) (@join p0 2592 81 162 b0_2592 (@join p0 2673 81 81 b0_2673 b0_2754))) (@join p0 2835 162 243 (@join p0 2835 81 81 b0_2835 b0_2916) (@join p0 2997 81 162 b0_2997 (@join p0 3078 81 81 b0_3078 b0_3159)))))) (@join p0 3240 1620 1701 (@join p0 3240 810 810 (@join p0 3240 405 405 (@join p0 3240 162 243 (@join p0 3240 81 81 b0_3240 b0_3321) (@join p0 3402 81 162 b0_3402 (@join p0 3483 81 81 b0_3483 b0_3564))) (@join p0 3645 162 243 (@join p0 3645 81 81 b0_3645 b0_3726) (@join p0 3807 81 162 b0_3807 (@join p0 3888 81 81 b0_3888 b0_3969)))) (@join p0 4050 405 405 (@join p0 4050 162 243 (@join p0 4050 81 81 b0_4050 b0_4131) (@join p0 4212 81 162 b0_4212 (@join p0 4293 81 81 b0_4293 b0_4374))) (@join p0 4455 162 243 (@join p0 4455 81 81 b0_4455 b0_4536) (@join p0 4617 81 162 b0_4617 (@join p0 4698 81 81 b0_4698 b0_4779))))) (@join p0 4860 810 891 (@join p0 4860 405 405 (@join p0 4860 162 243 (@join p0 4860 81 81 b0_4860 b0_4941) (@join p0 5022 81 162 b0_5022 (@join p0 5103 81 81 b0_5103 b0_5184))) (@join p0 5265 162 243 (@join p0 5265 81 81 b0_5265 b0_5346) (@join p0 5427 81 162 b0_5427 (@join p0 5508 81 81 b0_5508 b0_5589)))) (@join p0 5670 405 486 (@join p0 5670 162 243 (@join p0 5670 81 81 b0_5670 b0_5751) (@join p0 5832 81 162 b0_5832 (@join p0 5913 81 81 b0_5913 b0_5994))) (@join p0 6075 243 243 (@join p0 6075 81 162 b0_6075 (@join p0 6156 81 81 b0_6156 b0_6237)) (@join p0 6318 81 162 b0_6318 (@join p0 6399 81 81 b0_6399 b0_6480)))))))

private def s1 : Round := ⟨0x200400000000000000000000000000000000006800000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006008000000000000000000000000000000000050003004000000000000000000000000000000000000000000000400800400000000000000000000008014000c0d,
  0x202800000040100000000000000000000000000000202400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000002028000000000000000000000000000000000000002024000000000000000000000000000000000000000000000000900400000000000000000000048004000c0d,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def p1 := tests (eLabel 1 (-1)) (fLabel 1 (-1) 5) s0.after s1
private theorem b1_0 : segment p1 0 81=true := by decide +kernel
private theorem b1_81 : segment p1 81 81=true := by decide +kernel
private theorem b1_162 : segment p1 162 81=true := by decide +kernel
private theorem b1_243 : segment p1 243 81=true := by decide +kernel
private theorem b1_324 : segment p1 324 81=true := by decide +kernel
private theorem b1_405 : segment p1 405 81=true := by decide +kernel
private theorem b1_486 : segment p1 486 81=true := by decide +kernel
private theorem b1_567 : segment p1 567 81=true := by decide +kernel
private theorem b1_648 : segment p1 648 81=true := by decide +kernel
private theorem b1_729 : segment p1 729 81=true := by decide +kernel
private theorem b1_810 : segment p1 810 81=true := by decide +kernel
private theorem b1_891 : segment p1 891 81=true := by decide +kernel
private theorem b1_972 : segment p1 972 81=true := by decide +kernel
private theorem b1_1053 : segment p1 1053 81=true := by decide +kernel
private theorem b1_1134 : segment p1 1134 81=true := by decide +kernel
private theorem b1_1215 : segment p1 1215 81=true := by decide +kernel
private theorem b1_1296 : segment p1 1296 81=true := by decide +kernel
private theorem b1_1377 : segment p1 1377 81=true := by decide +kernel
private theorem b1_1458 : segment p1 1458 81=true := by decide +kernel
private theorem b1_1539 : segment p1 1539 81=true := by decide +kernel
private theorem b1_1620 : segment p1 1620 81=true := by decide +kernel
private theorem b1_1701 : segment p1 1701 81=true := by decide +kernel
private theorem b1_1782 : segment p1 1782 81=true := by decide +kernel
private theorem b1_1863 : segment p1 1863 81=true := by decide +kernel
private theorem b1_1944 : segment p1 1944 81=true := by decide +kernel
private theorem b1_2025 : segment p1 2025 81=true := by decide +kernel
private theorem b1_2106 : segment p1 2106 81=true := by decide +kernel
private theorem b1_2187 : segment p1 2187 81=true := by decide +kernel
private theorem b1_2268 : segment p1 2268 81=true := by decide +kernel
private theorem b1_2349 : segment p1 2349 81=true := by decide +kernel
private theorem b1_2430 : segment p1 2430 81=true := by decide +kernel
private theorem b1_2511 : segment p1 2511 81=true := by decide +kernel
private theorem b1_2592 : segment p1 2592 81=true := by decide +kernel
private theorem b1_2673 : segment p1 2673 81=true := by decide +kernel
private theorem b1_2754 : segment p1 2754 81=true := by decide +kernel
private theorem b1_2835 : segment p1 2835 81=true := by decide +kernel
private theorem b1_2916 : segment p1 2916 81=true := by decide +kernel
private theorem b1_2997 : segment p1 2997 81=true := by decide +kernel
private theorem b1_3078 : segment p1 3078 81=true := by decide +kernel
private theorem b1_3159 : segment p1 3159 81=true := by decide +kernel
private theorem b1_3240 : segment p1 3240 81=true := by decide +kernel
private theorem b1_3321 : segment p1 3321 81=true := by decide +kernel
private theorem b1_3402 : segment p1 3402 81=true := by decide +kernel
private theorem b1_3483 : segment p1 3483 81=true := by decide +kernel
private theorem b1_3564 : segment p1 3564 81=true := by decide +kernel
private theorem b1_3645 : segment p1 3645 81=true := by decide +kernel
private theorem b1_3726 : segment p1 3726 81=true := by decide +kernel
private theorem b1_3807 : segment p1 3807 81=true := by decide +kernel
private theorem b1_3888 : segment p1 3888 81=true := by decide +kernel
private theorem b1_3969 : segment p1 3969 81=true := by decide +kernel
private theorem b1_4050 : segment p1 4050 81=true := by decide +kernel
private theorem b1_4131 : segment p1 4131 81=true := by decide +kernel
private theorem b1_4212 : segment p1 4212 81=true := by decide +kernel
private theorem b1_4293 : segment p1 4293 81=true := by decide +kernel
private theorem b1_4374 : segment p1 4374 81=true := by decide +kernel
private theorem b1_4455 : segment p1 4455 81=true := by decide +kernel
private theorem b1_4536 : segment p1 4536 81=true := by decide +kernel
private theorem b1_4617 : segment p1 4617 81=true := by decide +kernel
private theorem b1_4698 : segment p1 4698 81=true := by decide +kernel
private theorem b1_4779 : segment p1 4779 81=true := by decide +kernel
private theorem b1_4860 : segment p1 4860 81=true := by decide +kernel
private theorem b1_4941 : segment p1 4941 81=true := by decide +kernel
private theorem b1_5022 : segment p1 5022 81=true := by decide +kernel
private theorem b1_5103 : segment p1 5103 81=true := by decide +kernel
private theorem b1_5184 : segment p1 5184 81=true := by decide +kernel
private theorem b1_5265 : segment p1 5265 81=true := by decide +kernel
private theorem b1_5346 : segment p1 5346 81=true := by decide +kernel
private theorem b1_5427 : segment p1 5427 81=true := by decide +kernel
private theorem b1_5508 : segment p1 5508 81=true := by decide +kernel
private theorem b1_5589 : segment p1 5589 81=true := by decide +kernel
private theorem b1_5670 : segment p1 5670 81=true := by decide +kernel
private theorem b1_5751 : segment p1 5751 81=true := by decide +kernel
private theorem b1_5832 : segment p1 5832 81=true := by decide +kernel
private theorem b1_5913 : segment p1 5913 81=true := by decide +kernel
private theorem b1_5994 : segment p1 5994 81=true := by decide +kernel
private theorem b1_6075 : segment p1 6075 81=true := by decide +kernel
private theorem b1_6156 : segment p1 6156 81=true := by decide +kernel
private theorem b1_6237 : segment p1 6237 81=true := by decide +kernel
private theorem b1_6318 : segment p1 6318 81=true := by decide +kernel
private theorem b1_6399 : segment p1 6399 81=true := by decide +kernel
private theorem b1_6480 : segment p1 6480 81=true := by decide +kernel
private theorem round1 : StripPruning.checked (eLabel 1 (-1)) (fLabel 1 (-1) 5) s0.after s1=true :=
  checked_segments (by decide +kernel) (@join p1 0 3240 3321 (@join p1 0 1620 1620 (@join p1 0 810 810 (@join p1 0 405 405 (@join p1 0 162 243 (@join p1 0 81 81 b1_0 b1_81) (@join p1 162 81 162 b1_162 (@join p1 243 81 81 b1_243 b1_324))) (@join p1 405 162 243 (@join p1 405 81 81 b1_405 b1_486) (@join p1 567 81 162 b1_567 (@join p1 648 81 81 b1_648 b1_729)))) (@join p1 810 405 405 (@join p1 810 162 243 (@join p1 810 81 81 b1_810 b1_891) (@join p1 972 81 162 b1_972 (@join p1 1053 81 81 b1_1053 b1_1134))) (@join p1 1215 162 243 (@join p1 1215 81 81 b1_1215 b1_1296) (@join p1 1377 81 162 b1_1377 (@join p1 1458 81 81 b1_1458 b1_1539))))) (@join p1 1620 810 810 (@join p1 1620 405 405 (@join p1 1620 162 243 (@join p1 1620 81 81 b1_1620 b1_1701) (@join p1 1782 81 162 b1_1782 (@join p1 1863 81 81 b1_1863 b1_1944))) (@join p1 2025 162 243 (@join p1 2025 81 81 b1_2025 b1_2106) (@join p1 2187 81 162 b1_2187 (@join p1 2268 81 81 b1_2268 b1_2349)))) (@join p1 2430 405 405 (@join p1 2430 162 243 (@join p1 2430 81 81 b1_2430 b1_2511) (@join p1 2592 81 162 b1_2592 (@join p1 2673 81 81 b1_2673 b1_2754))) (@join p1 2835 162 243 (@join p1 2835 81 81 b1_2835 b1_2916) (@join p1 2997 81 162 b1_2997 (@join p1 3078 81 81 b1_3078 b1_3159)))))) (@join p1 3240 1620 1701 (@join p1 3240 810 810 (@join p1 3240 405 405 (@join p1 3240 162 243 (@join p1 3240 81 81 b1_3240 b1_3321) (@join p1 3402 81 162 b1_3402 (@join p1 3483 81 81 b1_3483 b1_3564))) (@join p1 3645 162 243 (@join p1 3645 81 81 b1_3645 b1_3726) (@join p1 3807 81 162 b1_3807 (@join p1 3888 81 81 b1_3888 b1_3969)))) (@join p1 4050 405 405 (@join p1 4050 162 243 (@join p1 4050 81 81 b1_4050 b1_4131) (@join p1 4212 81 162 b1_4212 (@join p1 4293 81 81 b1_4293 b1_4374))) (@join p1 4455 162 243 (@join p1 4455 81 81 b1_4455 b1_4536) (@join p1 4617 81 162 b1_4617 (@join p1 4698 81 81 b1_4698 b1_4779))))) (@join p1 4860 810 891 (@join p1 4860 405 405 (@join p1 4860 162 243 (@join p1 4860 81 81 b1_4860 b1_4941) (@join p1 5022 81 162 b1_5022 (@join p1 5103 81 81 b1_5103 b1_5184))) (@join p1 5265 162 243 (@join p1 5265 81 81 b1_5265 b1_5346) (@join p1 5427 81 162 b1_5427 (@join p1 5508 81 81 b1_5508 b1_5589)))) (@join p1 5670 405 486 (@join p1 5670 162 243 (@join p1 5670 81 81 b1_5670 b1_5751) (@join p1 5832 81 162 b1_5832 (@join p1 5913 81 81 b1_5913 b1_5994))) (@join p1 6075 243 243 (@join p1 6075 81 162 b1_6075 (@join p1 6156 81 81 b1_6156 b1_6237)) (@join p1 6318 81 162 b1_6318 (@join p1 6399 81 81 b1_6399 b1_6480)))))))

def rounds : List Round := [s0,s1]
theorem checked : proofTable (eLabel 1 (-1)) (fLabel 1 (-1) 5) (2^6561-1) rounds=true := by
  unfold rounds
  refine Bool.and_eq_true_iff.mpr ⟨round0,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨round1,?_⟩
  decide +kernel

end Strip13Case8
