import IntermediateTail

/-!
Closure at 0130. Applying the theorem with c,d interchanged gives
the 0120 seed. No conclusion of the auxiliary numerical calculation
is used in this derivation.

These are straight-line proof terms. A w-index names a normalized
bracket value. Each z-line proves an ordinary equality. An h-index
matches a row of center-proof.json where applicable. The search and
its normalization are outside the trusted base.
-/

namespace UniversalInvolutionGroup.ColourDescent.Atom

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem marked_tail (a b c d : Atom) (cov : Covers a b c d) :
    H (k (k (k a b) d) a) := by
  let w5 := k a d
  let w6 := k a b
  let w7 := k b d
  let w8 := k b w5
  let w9 := k b c
  let w10 := k a c
  let w11 := k c d
  let w12 := k c w5
  let w13 := k b w12
  let w14 := k d w10
  let w15 := k a w12
  let w16 := k a w13
  let w17 := k a w9
  let w18 := k d w9
  let w19 := k w5 w9
  let w21 := k c w6
  let w22 := k d w6
  let w23 := k a w8
  let w24 := k w6 w12
  let w27 := k b w17
  let w28 := k b w10
  let w29 := k c w17
  let w30 := k d w17
  let w31 := k a w19
  let w33 := k w9 w16
  let w34 := k c w8
  let w35 := k b w19
  let w36 := k a w7
  let w37 := k d w8
  let w38 := k a w11
  let w39 := k d w12
  let w41 := k a w34
  let w48 := k c w22
  let w49 := k a w48
  let w50 := k b w11
  let w51 := k w6 w11
  let w52 := k d w48
  let w53 := k w5 w48
  let w55 := k c w23
  let w56 := k w8 w10
  let w57 := k a w21
  let w58 := k w10 w22
  let w59 := k a w55
  let w61 := k d w55
  let w62 := k b w14
  let w63 := k w6 w14
  let w67 := k w5 w24
  let w69 := k b w55
  let w70 := k b w67
  let w71 := k w8 w17
  let w72 := k d w21
  let w78 := k c w18
  let w90 := k w6 w34
  let w92 := k a w35
  let w99 := k w6 w30
  let w100 := k b w31
  let w101 := k a w69
  let w106 := k a w18
  let w107 := k d w19
  let w108 := k w7 w19
  let w115 := k d w69
  let w117 := k w5 w69
  let w119 := k w8 w33
  let w128 := k c w117
  let w129 := k d w28
  let w130 := k w5 w28
  let w146 := k c w14
  let w155 := k w10 w18
  let w163 := k a w62
  let w164 := k w5 w62
  let w182 := k b w56
  let w183 := k a w129
  let w185 := k w6 w129
  let w189 := k b w59
  let w190 := k c w101
  let w191 := k a w50
  let w197 := k b w61
  let w198 := k c w115
  let w202 := k d w190
  let w203 := k b w38
  let w204 := k a w51
  let w206 := k w5 w203
  let w207 := k w22 w38
  let w209 := k d w204
  let w210 := k a w61
  let w214 := k d w58
  let w215 := k w11 w58
  let w216 := k d w59
  let w218 := k c w216
  let w232 := k a w202
  let w233 := k c w191
  let w234 := k w9 w191
  let w243 := k d w191
  let w247 := k w6 w243
  let w250 := k a w197
  let w251 := k w55 w191
  let w303 := k b w202
  let w392 := k b w41
  let w393 := k w8 w41
  let w404 := k w9 w56
  let w405 := k a w404
  let w407 := k w9 w130
  let w410 := k c w92
  let w411 := k b w404
  let w422 := k a w90
  let w434 := k d w130
  let w435 := k b w183
  let w436 := k a w185
  let w438 := k d w436
  let w450 := k w8 w129
  let w470 := k a w72
  let w528 := k a w119
  let w530 := k c w189
  let w531 := k b w434
  let w532 := k a w531
  let w533 := k d w189
  let w534 := k d w163
  let w535 := k a w164
  let w536 := k b w63
  let w538 := k b w535
  let w539 := k d w536
  let w540 := k a w539
  let w542 := k b w216
  let w544 := k w11 w470
  let w547 := k b w544
  let w554 := k a w52
  let w567 := k w5 w547
  let w568 := k w6 w55
  let w614 := k c w210
  let w615 := k c w197
  let w619 := k b w614
  let w625 := k a w619
  let w626 := k c w106
  let w627 := k w11 w106
  let w636 := k b w106
  let w639 := k w5 w636
  let w643 := k a w115
  let w644 := k w55 w106
  let w647 := k c w37
  let w649 := k a w647
  let w668 := k d w619
  let w722 := k d w49
  let w729 := k a w215
  let w731 := k w11 w63
  let w734 := k c w554
  let w735 := k d w215
  let w747 := k a w53
  let w840 := k a w567
  let w847 := k c w643
  let w848 := k w10 w115
  let w857 := k a w847
  let w868 := k w9 w30
  let w927 := k a w198
  let w929 := k b w927
  let w950 := k b w857
  let w955 := k b w647
  let w964 := k d w847
  let w965 := k d w927
  let w966 := k d w626
  let w993 := k w5 w847
  let w1013 := k d w857
  let w1014 := k a w78
  let w1015 := k c w155
  let w1023 := k b w1014
  let w1024 := k d w1014
  let w1039 := k w22 w1015
  let w1054 := k w18 w59
  let w1057 := k w50 w59
  let w1060 := k a w1039
  let w1073 := k w9 w216
  let w1080 := k c w542
  let w1081 := k d w1080
  let w1082 := k b w218
  let w1083 := k c w1073
  let w1095 := k d w1060
  let w1098 := k d w1082
  let w1099 := k w11 w191
  let w1100 := k w11 w1057
  let w1101 := k d w1083
  let w1109 := k c w627
  let w1110 := k b w627
  let w1113 := k w5 w1110
  let w1116 := k a w1113
  let w1117 := k w11 w644
  let w1137 := k w23 w1109
  let w1143 := k c w1116
  let w1144 := k c w848
  let w1161 := k w23 w647
  let w1164 := k d w393
  let w1165 := k d w128
  let w1172 := k c w250
  let w1173 := k w10 w197
  let w1181 := k a w1172
  let w1196 := k b w1172
  let w1197 := k a w615
  let w1198 := k b w1197
  let w1199 := k b w233
  let w1229 := k w6 w1172
  let w1249 := k b w1181
  let w1309 := k d w1197
  let w1326 := k d w1181
  let w1340 := k w11 w189
  let w1346 := k c w533
  let w1347 := k b w1346
  let w1348 := k d w530
  let w1349 := k c w1340
  let w1361 := k b w1060
  let w1363 := k b w1348
  let w1364 := k w9 w1054
  let w1365 := k b w1349
  let w1373 := k c w234
  let w1374 := k d w234
  let w1376 := k w8 w234
  let w1378 := k w6 w1374
  let w1380 := k a w1376
  let w1381 := k w9 w251
  let w1401 := k w23 w1373
  let w1407 := k c w1380
  let w1408 := k c w1173
  let w1598 := k w7 w183
  let w2314 := k b w649
  let w2315 := k d w450
  let w2324 := k w5 w108
  have z1_23 : (k a w23) = e := (Eq.trans (sym a w23) (rep_l a w8))
  have z1_5 : (k a w5) = e := (Eq.trans (sym a w5) (rep_l a d))
  have z2_23 : (k b w23) = e := (Eq.trans (Eq.trans (sym b w23) (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl b)))) (mid w5 a b (Eq.trans (sym w5 a) z1_5)))
  have z1_59 : (k a w59) = e := (Eq.trans (sym a w59) (rep_l a w55))
  have z10_23 : (k w10 w23) = w59 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl a))) (rotate w23 c a (Eq.trans (sym w23 a) z1_23)))) (sym w55 a))
  have z1_56 : (k a w56) = w59 := (Eq.trans (Eq.trans (sym a w56) (Eq.symm (Eq.trans (nest a c w8) (congr (sym w10 w8) (Eq.refl a))))) z10_23)
  have z1_10 : (k a w10) = e := (Eq.trans (sym a w10) (rep_l a c))
  have z1_189 : (k a w189) = e := (Eq.trans (Eq.trans (sym a w189) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (congr (sym w5 b) (Eq.refl w10)) (Eq.refl a)) (Eq.trans (sym w56 a) z1_56)) (Eq.refl b)) (sym w59 b)) (Eq.refl a)))) (adjacent_b a w5 w10 b z1_5 z1_10))
  have z2_189 : (k b w189) = e := (Eq.trans (sym b w189) (rep_l b w59))
  have z3_9 : (k c w9) = e := (Eq.trans (Eq.trans (sym c w9) (Eq.symm (congr (sym c b) (Eq.refl c)))) (rep_l c b))
  have z1_29 : (k a w29) = e := (Eq.trans (Eq.trans (sym a w29) (Eq.symm (congr (Eq.trans (congr (sym w9 a) (Eq.refl c)) (sym w17 c)) (Eq.refl a)))) (mid w9 c a (Eq.trans (sym w9 c) z3_9)))
  have z2_29 : (k b w29) = e := (Eq.trans (Eq.trans (sym b w29) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym c b) (Eq.refl a)) (sym w9 a)) (Eq.refl c)) (sym w17 c)) (Eq.refl b)))) (top_pair c b a))
  have z23_29 : (k w23 w29) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl w29))) (path_middle a w29 w5 b z1_29 z1_5 (Eq.trans (sym w29 b) z2_29)))
  have z9_23 : (k w9 w23) = w69 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl b))) (rotate w23 c b (Eq.trans (sym w23 b) z2_23)))) (sym w55 b))
  have z17_23 : (k w17 w23) = w101 := (Eq.trans (Eq.trans (rotate a w9 w23 z1_23) (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl a))) (sym w69 a))
  have z3_69 : (k c w69) = e := (Eq.trans (Eq.trans (sym c w69) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl c)))) (mid w23 b c (Eq.trans (sym w23 b) z2_23)))
  have z1_190 : (k a w190) = e := (Eq.trans (Eq.trans (sym a w190) (Eq.symm (congr (Eq.trans (congr (sym w69 a) (Eq.refl c)) (sym w101 c)) (Eq.refl a)))) (mid w69 c a (Eq.trans (sym w69 c) z3_69)))
  have z2_190 : (k b w190) = e := (Eq.trans (Eq.trans (sym b w190) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl a)) (sym w69 a)) (Eq.refl c)) (sym w101 c)) (Eq.refl b)))) (adjacent_a w23 b a c (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w23 a) z1_23)))
  have z3_190 : (k c w190) = e := (Eq.trans (sym c w190) (rep_l c w101))
  have z1_232 : (k a w232) = e := (Eq.trans (sym a w232) (rep_l a w202))
  have z2_9 : (k b w9) = e := (Eq.trans (sym b w9) (rep_l b c))
  have z8_9 : (k w8 w9) = w35 := (Eq.trans (Eq.trans (rotate b w5 w9 z2_9) (congr (sym w9 w5) (Eq.refl b))) (sym w19 b))
  have z8_56 : (k w8 w56) = e := (Eq.trans (sym w8 w56) (rep_l w8 w10))
  have z3_35 : (k c w35) = e := (Eq.trans (Eq.trans (sym c w35) (Eq.symm (congr (Eq.trans (congr (sym w9 w5) (Eq.refl b)) (sym w19 b)) (Eq.refl c)))) (top_pair b c w5))
  have z10_35 : (k w10 w35) = w410 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl w35))) (rotate c a w35 z3_35)) (congr (sym w35 a) (Eq.refl c))) (sym w92 c))
  have z2_35 : (k b w35) = e := (Eq.trans (sym b w35) (rep_l b w19))
  have z8_28 : (k w8 w28) = w182 := (Eq.trans (nest b w5 w10) (sym w56 b))
  have z3_10 : (k c w10) = e := (Eq.trans (Eq.trans (sym c w10) (Eq.symm (congr (sym c a) (Eq.refl c)))) (rep_l c a))
  have z9_28 : (k w9 w28) = e := (Eq.trans (Eq.symm (congr (sym c b) (sym w10 b))) (fork c w10 b z3_10))
  have z9_182 : (k w9 w182) = w411 := (Eq.trans (Eq.trans (sym w9 w182) (Eq.symm (rotate w9 w56 b (Eq.trans (sym w9 b) z2_9)))) (sym w404 b))
  have z28_35 : (k w28 w35) = w411 := (Eq.trans (Eq.trans (sym w28 w35) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w28 w8) z8_28) (Eq.refl w9))) (rotate w28 w8 w9 (Eq.trans (sym w28 w9) z9_28))) (congr (Eq.trans (sym w9 w8) z8_9) (Eq.refl w28))))) (Eq.trans (sym w182 w9) z9_182))
  have z2_410 : (k b w410) = w411 := (Eq.trans (Eq.trans (sym b w410) (Eq.symm (Eq.trans (rotate b w10 w35 z2_35) (congr (Eq.trans (sym w35 w10) z10_35) (Eq.refl b))))) z28_35)
  have z5_35 : (k w5 w35) = e := (Eq.trans (Eq.trans (sym w5 w35) (Eq.symm (congr (Eq.trans (congr (sym w9 w5) (Eq.refl b)) (sym w19 b)) (Eq.refl w5)))) (mid w9 b w5 (Eq.trans (sym w9 b) z2_9)))
  have z5_410 : (k w5 w410) = e := (Eq.trans (Eq.trans (sym w5 w410) (Eq.symm (congr (Eq.trans (congr (sym w35 a) (Eq.refl c)) (sym w92 c)) (Eq.refl w5)))) (path_left w35 w5 c a (Eq.trans (sym w35 w5) z5_35) (Eq.trans (sym w35 c) z3_35) (Eq.trans (sym w5 a) z1_5)))
  have z2_28 : (k b w28) = e := (Eq.trans (sym b w28) (rep_l b w10))
  have z2_130 : (k b w130) = w182 := (Eq.trans (Eq.trans (sym b w130) (Eq.symm (Eq.trans (rotate b w5 w28 z2_28) (congr (sym w28 w5) (Eq.refl b))))) z8_28)
  have z2_407 : (k b w407) = w411 := (Eq.trans (Eq.trans (sym b w407) (Eq.symm (Eq.trans (Eq.symm (congr (Eq.refl (k b c)) z2_130)) (nest b c w130)))) z9_182)
  have z5_411 : (k w5 w411) = e := (Eq.trans (Eq.trans (sym w5 w411) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w28 w5) (Eq.refl w9)) (sym w130 w9)) (Eq.refl b)) (Eq.trans (sym w407 b) z2_407)) (Eq.refl w5)))) (star w28 w9 b w5 (Eq.trans (sym w28 w9) z9_28) (Eq.trans (sym w28 b) z2_28) (Eq.trans (sym w9 b) z2_9)).1)
  have z8_410 : (k w8 w410) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl w410))) (rotate w5 b w410 z5_410)) (congr (Eq.trans (sym w410 b) z2_410) (Eq.refl w5))) (Eq.trans (sym w411 w5) z5_411))
  have z35_56 : (k w35 w56) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr z8_9 (Eq.refl (k w8 w10)))) (nest w8 w9 w10)) (congr (Eq.trans (congr z8_9 (Eq.refl w10)) (Eq.trans (sym w35 w10) z10_35)) (Eq.refl w8))) (Eq.trans (sym w410 w8) z8_410))
  have z8_404 : (k w8 w404) = e := (Eq.trans (Eq.trans (sym w8 w404) (Eq.trans (Eq.trans (Eq.symm (congr (sym w56 w9) (Eq.refl w8))) (rotate w56 w9 w8 (Eq.trans (sym w56 w8) z8_56))) (congr z8_9 (Eq.refl w56)))) z35_56)
  have z23_56 : (k w23 w56) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a w8)) (sym w10 w8))) (fork a w10 w8 z1_10))
  have z10_69 : (k w10 w69) = w190 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w69 a) (Eq.refl c))) (rotate w69 a c (Eq.trans (sym w69 c) z3_69))) (congr (sym c a) (Eq.refl w69)))) (sym w101 c))
  have z5_8 : (k w5 w8) = e := (Eq.trans (Eq.trans (sym w5 w8) (Eq.symm (congr (sym w5 b) (Eq.refl w5)))) (rep_l w5 b))
  have z5_23 : (k w5 w23) = e := (Eq.trans (sym w5 w23) (both z1_5 (Eq.trans (sym w8 w5) z5_8)))
  have z8_69 : (k w8 w69) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b w5)) (Eq.trans (sym w23 w9) z9_23))) (path b w23 w9 w5 z2_23 z2_9 (Eq.trans (sym w23 w5) z5_23)))
  have z5_190 : (k w5 w190) = w232 := (Eq.trans (Eq.trans (rotate a d w190 z1_190) (congr (sym w190 d) (Eq.refl a))) (sym w202 a))
  have z5_101 : (k w5 w101) = e := (Eq.trans (Eq.trans (sym w5 w101) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl w9)) (Eq.trans (sym w23 w9) z9_23)) (Eq.refl a)) (sym w69 a)) (Eq.refl w5)))) (matching_a w5 a b w9 (Eq.trans (sym w5 a) z1_5) z2_9))
  have z12_101 : (k w12 w101) = w232 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w101))) (rotate w5 c w101 z5_101)) (congr (sym w101 c) (Eq.refl w5))) (Eq.trans (sym w190 w5) z5_190))
  have z2_101 : (k b w101) = e := (Eq.trans (Eq.trans (sym b w101) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl a)) (sym w69 a)) (Eq.refl b)))) (path_left w23 b a w9 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w23 a) z1_23) z2_9))
  have z12_55 : (k w12 w55) = e := (Eq.trans (Eq.symm (congr (sym w5 c) (sym w23 c))) (fork w5 w23 c z5_23))
  have z13_69 : (k w13 w69) = e := (Eq.trans (Eq.symm (congr (sym w12 b) (sym w55 b))) (fork w12 w55 b z12_55))
  have z5_12 : (k w5 w12) = e := (Eq.trans (Eq.trans (sym w5 w12) (Eq.symm (congr (sym w5 c) (Eq.refl w5)))) (rep_l w5 c))
  have z8_13 : (k w8 w13) = e := (Eq.trans (Eq.symm (congr (sym w5 b) (sym w12 b))) (fork w5 w12 b z5_12))
  have z16_23 : (k w16 w23) = e := (Eq.trans (Eq.trans (sym w16 w23) (Eq.symm (congr (sym w8 a) (sym w13 a)))) (fork w8 w13 a z8_13))
  have z3_12 : (k c w12) = e := (Eq.trans (sym c w12) (rep_l c w5))
  have z9_13 : (k w9 w13) = e := (Eq.trans (Eq.symm (congr (sym c b) (sym w12 b))) (fork c w12 b z3_12))
  have z1_33 : (k a w33) = e := (Eq.trans (Eq.trans (sym a w33) (Eq.symm (congr (Eq.trans (congr (sym w13 a) (Eq.refl w9)) (sym w16 w9)) (Eq.refl a)))) (mid w13 w9 a (Eq.trans (sym w13 w9) z9_13)))
  have z23_33 : (k w23 w33) = w528 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w33 w8) (Eq.refl a))) (rotate w33 w8 a (Eq.trans (sym w33 a) z1_33)))) (sym w119 a))
  have z16_69 : (k w16 w69) = w528 := (Eq.trans (Eq.trans (sym w16 w69) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w16 w9) (Eq.refl w23))) (rotate w16 w9 w23 z16_23)) (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl w16))))) (Eq.trans (sym w33 w23) z23_33))
  have z13_101 : (k w13 w101) = w528 := (Eq.trans (Eq.trans (sym w13 w101) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w13 a) (Eq.refl w69))) (rotate w13 a w69 z13_69)) (congr (sym w69 a) (Eq.refl w13))))) z16_69)
  have z2_232 : (k b w232) = w528 := (Eq.trans (Eq.trans (sym b w232) (Eq.symm (Eq.trans (rotate b w12 w101 z2_101) (congr (Eq.trans (sym w101 w12) z12_101) (Eq.refl b))))) z13_101)
  have z8_190 : (k w8 w190) = w528 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w190 w5) z5_190) (Eq.refl b))) (rotate w190 w5 b (Eq.trans (sym w190 b) z2_190)))) (Eq.trans (sym w232 b) z2_232))
  have z56_69 : (k w56 w69) = w528 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w69 w10) z10_69) (Eq.refl w8))) (rotate w69 w10 w8 (Eq.trans (sym w69 w8) z8_69)))) (Eq.trans (sym w190 w8) z8_190))
  have z23_404 : (k w23 w404) = w528 := (Eq.trans (Eq.trans (sym w23 w404) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl w56))) (rotate w23 w9 w56 z23_56)) (congr (sym w56 w9) (Eq.refl w23))))) (Eq.trans (sym w69 w56) z56_69))
  have z8_405 : (k w8 w405) = w528 := (Eq.trans (Eq.trans (sym w8 w405) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w8 a) (Eq.refl w404))) (rotate w8 a w404 z8_404)) (congr (sym w404 a) (Eq.refl w8))))) z23_404)
  have z2_8 : (k b w8) = e := (Eq.trans (sym b w8) (rep_l b w5))
  have z9_34 : (k w9 w34) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b c)) (sym w8 c))) (fork b w8 c z2_8))
  have h5294 : H w528 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym c a) (Eq.refl w8)) (sym w10 w8)) (Eq.refl w9)) (sym w56 w9)) (Eq.refl a)) (sym w404 a)) (Eq.refl w8)) (Eq.trans (sym w405 w8) z8_405)) (lift_eq (Eq.symm (class_two c w8 w9 a z3_9 (Eq.trans (sym w34 w9) z9_34) (Eq.trans (congr z8_9 (Eq.refl c)) (Eq.trans (sym w35 c) z3_35))).2.1) hz))
  have z3_232 : (k c w232) = e := (Eq.trans (Eq.trans (sym c w232) (Eq.symm (congr (Eq.trans (congr (sym w101 c) (Eq.refl w5)) (Eq.trans (sym w190 w5) z5_190)) (Eq.refl c)))) (mid w101 w5 c (Eq.trans (sym w101 w5) z5_101)))
  have z4_232 : (k d w232) = e := (Eq.trans (Eq.trans (sym d w232) (Eq.symm (congr (Eq.trans (congr (sym w190 d) (Eq.refl a)) (sym w202 a)) (Eq.refl d)))) (mid w190 a d (Eq.trans (sym w190 a) z1_190)))
  have h1959 : H w232 := cov w232 (lift_eq (Eq.symm (Eq.trans (sym w232 a) z1_232)) hz) (lift_eq (Eq.symm (Eq.trans (sym w232 b) z2_232)) h5294) (lift_eq (Eq.symm (Eq.trans (sym w232 c) z3_232)) hz) (lift_eq (Eq.symm (Eq.trans (sym w232 d) z4_232)) hz)
  have z1_6 : (k a w6) = e := (Eq.trans (sym a w6) (rep_l a b))
  have z5_6 : (k w5 w6) = w23 := (Eq.trans (Eq.trans (nest a d b) (congr (sym w5 b) (Eq.refl a))) (sym w8 a))
  have z1_22 : (k a w22) = w23 := (Eq.trans (Eq.trans (sym a w22) (Eq.symm (Eq.trans (rotate a d w6 z1_6) (congr (sym w6 d) (Eq.refl a))))) z5_6)
  have z6_17 : (k w6 w17) = e := (Eq.trans (Eq.symm (congr (sym b a) (sym w9 a))) (fork b w9 a z2_9))
  have z17_22 : (k w17 w22) = w99 := (Eq.trans (Eq.trans (sym w17 w22) (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 d) (Eq.refl w17))) (rotate w6 d w17 z6_17)) (congr (sym w17 d) (Eq.refl w6)))) (sym w30 w6))
  have z1_99 : (k a w99) = w101 := (Eq.trans (Eq.trans (sym a w99) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.refl (k a w9)) z1_22)) (nest a w9 w22)) (congr z17_22 (Eq.refl a))))) z17_23)
  have z1_17 : (k a w17) = e := (Eq.trans (sym a w17) (rep_l a w9))
  have z4_101 : (k d w101) = e := (Eq.trans (Eq.trans (sym d w101) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w17 d) (Eq.refl w6)) (sym w30 w6)) (Eq.refl a)) (Eq.trans (sym w99 a) z1_99)) (Eq.refl d)))) (star w17 w6 a d (Eq.trans (sym w17 w6) z6_17) (Eq.trans (sym w17 a) z1_17) (Eq.trans (sym w6 a) z1_6)).1)
  have z11_101 : (k w11 w101) = w202 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w101 c) (Eq.refl d))) (rotate w101 c d (Eq.trans (sym w101 d) z4_101))) (congr (sym d c) (Eq.refl w101)))) (sym w190 d))
  have z50_101 : (k w50 w101) = w303 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w101 w11) z11_101) (Eq.refl b))) (rotate w101 w11 b (Eq.trans (sym w101 b) z2_101)))) (sym w202 b))
  have z4_23 : (k d w23) = e := (Eq.trans (Eq.trans (sym d w23) (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl d)))) (top_pair a d b))
  have z11_55 : (k w11 w55) = e := (Eq.trans (Eq.symm (congr (sym d c) (sym w23 c))) (fork d w23 c z4_23))
  have z50_69 : (k w50 w69) = e := (Eq.trans (Eq.symm (congr (sym w11 b) (sym w55 b))) (fork w11 w55 b z11_55))
  have z1_303 : (k a w303) = e := (Eq.trans (Eq.trans (sym a w303) (Eq.symm (congr (Eq.trans (congr (sym w69 a) (Eq.refl w50)) (Eq.trans (sym w101 w50) z50_101)) (Eq.refl a)))) (mid w69 w50 a (Eq.trans (sym w69 w50) z50_69)))
  have z2_303 : (k b w303) = e := (Eq.trans (sym b w303) (rep_l b w202))
  have z7_190 : (k w7 w190) = w303 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w190 d) (Eq.refl b))) (rotate w190 d b (Eq.trans (sym w190 b) z2_190)))) (sym w202 b))
  have z7_101 : (k w7 w101) = e := (both z2_101 z4_101)
  have z3_303 : (k c w303) = e := (Eq.trans (Eq.trans (sym c w303) (Eq.symm (congr (Eq.trans (congr (sym w101 c) (Eq.refl w7)) (Eq.trans (sym w190 w7) z7_190)) (Eq.refl c)))) (mid w101 w7 c (Eq.trans (sym w101 w7) z7_101)))
  have z4_303 : (k d w303) = e := (Eq.trans (Eq.trans (sym d w303) (Eq.symm (congr (Eq.trans (congr (sym w190 d) (Eq.refl b)) (sym w202 b)) (Eq.refl d)))) (mid w190 b d (Eq.trans (sym w190 b) z2_190)))
  have h1982 : H w303 := cov w303 (lift_eq (Eq.symm (Eq.trans (sym w303 a) z1_303)) hz) (lift_eq (Eq.symm (Eq.trans (sym w303 b) z2_303)) hz) (lift_eq (Eq.symm (Eq.trans (sym w303 c) z3_303)) hz) (lift_eq (Eq.symm (Eq.trans (sym w303 d) z4_303)) hz)
  have z3_202 : (k c w202) = e := (Eq.trans (Eq.trans (sym c w202) (Eq.symm (congr (Eq.trans (congr (sym w101 c) (Eq.refl d)) (sym w190 d)) (Eq.refl c)))) (mid w101 d c (Eq.trans (sym w101 d) z4_101)))
  have z4_202 : (k d w202) = e := (Eq.trans (sym d w202) (rep_l d w190))
  have h787 : H w202 := cov w202 (lift_eq (Eq.symm (sym w202 a)) h1959) (lift_eq (Eq.symm (sym w202 b)) h1982) (lift_eq (Eq.symm (Eq.trans (sym w202 c) z3_202)) hz) (lift_eq (Eq.symm (Eq.trans (sym w202 d) z4_202)) hz)
  have h380 : H w190 := cov w190 (lift_eq (Eq.symm (Eq.trans (sym w190 a) z1_190)) hz) (lift_eq (Eq.symm (Eq.trans (sym w190 b) z2_190)) hz) (lift_eq (Eq.symm (Eq.trans (sym w190 c) z3_190)) hz) (lift_eq (Eq.symm (sym w190 d)) h787)
  have z9_55 : (k w9 w55) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b c)) (sym w23 c))) (fork b w23 c z2_23))
  have z3_59 : (k c w59) = e := (Eq.trans (Eq.trans (sym c w59) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl a)) (sym w55 a)) (Eq.refl c)))) (mid w23 a c (Eq.trans (sym w23 a) z1_23)))
  have z9_59 : (k w9 w59) = w530 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w59 b) (Eq.refl c))) (rotate w59 b c (Eq.trans (sym w59 c) z3_59))) (congr (sym c b) (Eq.refl w59)))) (sym w189 c))
  have z17_55 : (k w17 w55) = w530 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w55 a) (Eq.refl w9))) (rotate w55 a w9 (Eq.trans (sym w55 w9) z9_55))) (congr (sym w9 a) (Eq.refl w55)))) (Eq.trans (sym w59 w9) z9_59))
  have h362 : H w530 := (lift_eq (Eq.trans (congr (sym w23 c) (Eq.refl w17)) (Eq.trans (sym w55 w17) z17_55)) (hall c w17 w23 (lift_eq (Eq.symm (Eq.trans (sym w29 w23) z23_29)) hz) (lift_eq (Eq.symm (Eq.trans (congr z17_23 (Eq.refl c)) (sym w101 c))) h380)))
  have z4_129 : (k d w129) = e := (Eq.trans (sym d w129) (rep_l d w28))
  have z4_5 : (k d w5) = e := (Eq.trans (Eq.trans (sym d w5) (Eq.symm (congr (sym d a) (Eq.refl d)))) (rep_l d a))
  have z5_129 : (k w5 w129) = w434 := (Eq.trans (Eq.trans (sym w5 w129) (Eq.symm (rotate w5 w28 d (Eq.trans (sym w5 d) z4_5)))) (sym w130 d))
  have z4_183 : (k d w183) = w434 := (Eq.trans (Eq.trans (sym d w183) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w129))) (rotate d a w129 z4_129)) (congr (sym w129 a) (Eq.refl d))))) z5_129)
  have z1_434 : (k a w434) = e := (Eq.trans (Eq.trans (sym a w434) (Eq.symm (congr (Eq.trans (congr (congr (sym d a) (Eq.refl w28)) (Eq.refl d)) (sym w130 d)) (Eq.refl a)))) (top_pair d a w28))
  have z6_434 : (k w6 w434) = w532 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w434 b) (Eq.refl a))) (rotate w434 b a (Eq.trans (sym w434 a) z1_434)))) (sym w531 a))
  have z6_10 : (k w6 w10) = w57 := (Eq.trans (Eq.trans (nest a b c) (congr (sym w6 c) (Eq.refl a))) (sym w21 a))
  have z1_28 : (k a w28) = w57 := (Eq.trans (Eq.trans (sym a w28) (Eq.symm (Eq.trans (rotate a b w10 z1_10) (congr (sym w10 b) (Eq.refl a))))) z6_10)
  have z2_57 : (k b w57) = e := (Eq.trans (Eq.trans (sym b w57) (Eq.symm (congr (Eq.trans (congr (sym w6 c) (Eq.refl a)) (sym w21 a)) (Eq.refl b)))) (top_pair a b c))
  have z6_28 : (k w6 w28) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a b)) (sym w10 b))) (fork a w10 b z1_10))
  have h3078 : H w532 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w28 d) (Eq.refl a)) (sym w129 a)) (Eq.refl d)) (Eq.trans (sym w183 d) z4_183)) (Eq.refl b)) (sym w434 b)) (Eq.refl a)) (sym w531 a)) (lift_eq (Eq.symm (class_two w28 a b d (Eq.trans (sym w28 b) z2_28) (Eq.trans (congr (Eq.trans (sym w28 a) z1_28) (Eq.refl b)) (Eq.trans (sym w57 b) z2_57)) z6_28).1) hz))
  have z6_183 : (k w6 w183) = w436 := (Eq.trans (Eq.trans (sym w6 w183) (Eq.symm (rotate w6 w129 a (Eq.trans (sym w6 a) z1_6)))) (sym w185 a))
  have z1_183 : (k a w183) = e := (Eq.trans (sym a w183) (rep_l a w129))
  have z1_435 : (k a w435) = w436 := (Eq.trans (Eq.trans (sym a w435) (Eq.symm (Eq.trans (rotate a b w183 z1_183) (congr (sym w183 b) (Eq.refl a))))) z6_183)
  have h365 : H w436 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w10 b) (Eq.refl d)) (sym w28 d)) (Eq.refl a)) (sym w129 a)) (Eq.refl b)) (sym w183 b)) (Eq.refl a)) (Eq.trans (sym w435 a) z1_435)) (b₂_base a c b d (b₂ a c b d (fun w l1 l2 l3 l4 => cov w l1 l3 l2 l4))))
  have h1282 : H w438 := (lift_eq (sym w436 d) (child w436 d h365))
  have z22_129 : (k w22 w129) = e := (Eq.trans (Eq.symm (congr (sym w6 d) (sym w28 d))) (fork w6 w28 d z6_28))
  have z23_28 : (k w23 w28) = w189 := (Eq.trans (Eq.trans (sym w23 w28) (Eq.trans (rotate b w10 w23 z2_23) (congr (Eq.trans (sym w23 w10) z10_23) (Eq.refl b)))) (sym w59 b))
  have z23_129 : (k w23 w129) = w533 := (Eq.trans (Eq.trans (sym w23 w129) (Eq.symm (Eq.trans (Eq.symm (congr z23_28 (Eq.refl d))) (rotate w23 w28 d (Eq.trans (sym w23 d) z4_23))))) (sym w189 d))
  have z22_183 : (k w22 w183) = w533 := (Eq.trans (Eq.trans (sym w22 w183) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w22 a) z1_22) (Eq.refl w129))) (rotate w22 a w129 z22_129)) (congr (sym w129 a) (Eq.refl w22))))) z23_129)
  have h366 : H w533 := (lift_eq (Eq.trans (congr (sym w6 d) (Eq.refl w183)) z22_183) (hall d w183 w6 (lift_eq (Eq.symm (Eq.trans (congr z4_183 (Eq.refl w6)) (Eq.trans (sym w434 w6) z6_434))) h3078) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w183 w6) z6_183) (Eq.refl d)) (sym w436 d))) h1282)))
  have h161 : H w189 := cov w189 (lift_eq (Eq.symm (Eq.trans (sym w189 a) z1_189)) hz) (lift_eq (Eq.symm (Eq.trans (sym w189 b) z2_189)) hz) (lift_eq (Eq.symm (sym w189 c)) h362) (lift_eq (Eq.symm (sym w189 d)) h366)
  have z1_58 : (k a w58) = w59 := (Eq.trans (Eq.trans (sym a w58) (Eq.symm (Eq.trans (Eq.symm (congr (Eq.refl (k a c)) z1_22)) (nest a c w22)))) z10_23)
  have z1_216 : (k a w216) = e := (Eq.trans (Eq.trans (sym a w216) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 d) (Eq.refl w10)) (sym w22 w10)) (Eq.refl a)) (Eq.trans (sym w58 a) z1_58)) (Eq.refl d)) (sym w59 d)) (Eq.refl a)))) (adjacent_b a w6 w10 d z1_6 z1_10))
  have z2_62 : (k b w62) = e := (Eq.trans (sym b w62) (rep_l b w14))
  have z6_62 : (k w6 w62) = w536 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym b a) (Eq.refl (k b w14)))) (nest b a w14)) (congr (congr (sym b a) (Eq.refl w14)) (Eq.refl b))) (sym w63 b))
  have z2_163 : (k b w163) = w536 := (Eq.trans (Eq.trans (sym b w163) (Eq.trans (Eq.trans (Eq.symm (congr (sym w62 a) (Eq.refl b))) (rotate w62 a b (Eq.trans (sym w62 b) z2_62))) (congr (sym b a) (Eq.refl w62)))) z6_62)
  have z1_536 : (k a w536) = e := (Eq.trans (Eq.trans (sym a w536) (Eq.symm (congr (Eq.trans (congr (congr (sym b a) (Eq.refl w14)) (Eq.refl b)) (sym w63 b)) (Eq.refl a)))) (top_pair b a w14))
  have z5_536 : (k w5 w536) = w540 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w536 d) (Eq.refl a))) (rotate w536 d a (Eq.trans (sym w536 a) z1_536)))) (sym w539 a))
  have z4_14 : (k d w14) = e := (Eq.trans (sym d w14) (rep_l d w10))
  have z5_10 : (k w5 w10) = w15 := (Eq.trans (Eq.trans (sym w5 w10) (Eq.symm (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl a))) (rotate w5 c a (Eq.trans (sym w5 a) z1_5))))) (sym w12 a))
  have z1_14 : (k a w14) = w15 := (Eq.trans (Eq.trans (sym a w14) (Eq.symm (Eq.trans (rotate a d w10 z1_10) (congr (sym w10 d) (Eq.refl a))))) z5_10)
  have z4_15 : (k d w15) = e := (Eq.trans (Eq.trans (sym d w15) (Eq.symm (congr (Eq.trans (congr (sym w5 c) (Eq.refl a)) (sym w12 a)) (Eq.refl d)))) (top_pair a d c))
  have z5_14 : (k w5 w14) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a d)) (sym w10 d))) (fork a w10 d z1_10))
  have h5929 : H w540 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w14 b) (Eq.refl a)) (sym w62 a)) (Eq.refl b)) (Eq.trans (sym w163 b) z2_163)) (Eq.refl d)) (sym w536 d)) (Eq.refl a)) (sym w539 a)) (lift_eq (Eq.symm (class_two w14 a d b (Eq.trans (sym w14 d) z4_14) (Eq.trans (congr (Eq.trans (sym w14 a) z1_14) (Eq.refl d)) (Eq.trans (sym w15 d) z4_15)) z5_14).1) hz))
  have z5_163 : (k w5 w163) = w535 := (Eq.trans (Eq.trans (sym w5 w163) (Eq.symm (rotate w5 w62 a (Eq.trans (sym w5 a) z1_5)))) (sym w164 a))
  have z1_163 : (k a w163) = e := (Eq.trans (sym a w163) (rep_l a w62))
  have z1_534 : (k a w534) = w535 := (Eq.trans (Eq.trans (sym a w534) (Eq.symm (Eq.trans (rotate a d w163 z1_163) (congr (sym w163 d) (Eq.refl a))))) z5_163)
  have h370 : H w535 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w10 d) (Eq.refl b)) (sym w14 b)) (Eq.refl a)) (sym w62 a)) (Eq.refl d)) (sym w163 d)) (Eq.refl a)) (Eq.trans (sym w534 a) z1_534)) (b₂_base a c d b (b₂ a c d b (fun w l1 l2 l3 l4 => cov w l1 l4 l2 l3))))
  have h3124 : H w538 := (lift_eq (sym w535 b) (child w535 b h370))
  have z8_62 : (k w8 w62) = e := (Eq.trans (Eq.symm (congr (sym w5 b) (sym w14 b))) (fork w5 w14 b z5_14))
  have z14_23 : (k w14 w23) = w216 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w10) z10_23) (Eq.refl d))) (rotate w23 w10 d (Eq.trans (sym w23 d) z4_23)))) (sym w59 d))
  have z23_62 : (k w23 w62) = w542 := (Eq.trans (Eq.trans (sym w23 w62) (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w14) z14_23) (Eq.refl b))) (rotate w23 w14 b (Eq.trans (sym w23 b) z2_23))))) (sym w216 b))
  have z8_163 : (k w8 w163) = w542 := (Eq.trans (Eq.trans (sym w8 w163) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w8 a) (Eq.refl w62))) (rotate w8 a w62 z8_62)) (congr (sym w62 a) (Eq.refl w8))))) z23_62)
  have h371 : H w542 := (lift_eq (Eq.trans (congr (sym w5 b) (Eq.refl w163)) z8_163) (hall b w163 w5 (lift_eq (Eq.symm (Eq.trans (congr z2_163 (Eq.refl w5)) (Eq.trans (sym w536 w5) z5_536))) h5929) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w163 w5) z5_163) (Eq.refl b)) (sym w535 b))) h3124)))
  have z10_55 : (k w10 w55) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a c)) (sym w23 c))) (fork a w23 c z1_23))
  have z3_61 : (k c w61) = e := (Eq.trans (Eq.trans (sym c w61) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl d)) (sym w55 d)) (Eq.refl c)))) (mid w23 d c (Eq.trans (sym w23 d) z4_23)))
  have z10_61 : (k w10 w61) = w614 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w61 a) (Eq.refl c))) (rotate w61 a c (Eq.trans (sym w61 c) z3_61))) (congr (sym c a) (Eq.refl w61)))) (sym w210 c))
  have z14_55 : (k w14 w55) = w614 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w55 d) (Eq.refl w10))) (rotate w55 d w10 (Eq.trans (sym w55 w10) z10_55))) (congr (sym w10 d) (Eq.refl w55)))) (Eq.trans (sym w61 w10) z10_61))
  have z1_614 : (k a w614) = e := (Eq.trans (Eq.trans (sym a w614) (Eq.symm (congr (Eq.trans (congr (sym w61 a) (Eq.refl c)) (sym w210 c)) (Eq.refl a)))) (mid w61 c a (Eq.trans (sym w61 c) z3_61)))
  have z1_625 : (k a w625) = e := (Eq.trans (sym a w625) (rep_l a w619))
  have z2_625 : (k b w625) = e := (Eq.trans (Eq.trans (sym b w625) (Eq.symm (congr (Eq.trans (congr (sym w614 b) (Eq.refl a)) (sym w619 a)) (Eq.refl b)))) (mid w614 a b (Eq.trans (sym w614 a) z1_614)))
  have z6_614 : (k w6 w614) = w625 := (Eq.trans (Eq.trans (rotate a b w614 z1_614) (congr (sym w614 b) (Eq.refl a))) (sym w619 a))
  have z11_23 : (k w11 w23) = w61 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl d))) (rotate w23 c d (Eq.trans (sym w23 d) z4_23))) (congr (sym d c) (Eq.refl w23)))) (sym w55 d))
  have z4_11 : (k d w11) = e := (Eq.trans (Eq.trans (sym d w11) (Eq.symm (congr (sym d c) (Eq.refl d)))) (rep_l d c))
  have z6_210 : (k w6 w210) = e := (Eq.trans (Eq.trans (sym w6 w210) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22)) (Eq.refl w11)) (Eq.trans (sym w23 w11) z11_23)) (Eq.refl a)) (sym w61 a)) (Eq.refl w6)))) (matching_a w6 a d w11 (Eq.trans (sym w6 a) z1_6) z4_11))
  have z3_625 : (k c w625) = e := (Eq.trans (Eq.trans (sym c w625) (Eq.symm (congr (Eq.trans (congr (sym w210 c) (Eq.refl w6)) (Eq.trans (sym w614 w6) z6_614)) (Eq.refl c)))) (mid w210 w6 c (Eq.trans (sym w210 w6) z6_210)))
  have z4_22 : (k d w22) = e := (Eq.trans (sym d w22) (rep_l d w6))
  have z11_22 : (k w11 w22) = w52 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w22 c) (Eq.refl d))) (rotate w22 c d (Eq.trans (sym w22 d) z4_22))) (congr (sym d c) (Eq.refl w22)))) (sym w48 d))
  have z22_58 : (k w22 w58) = e := (Eq.trans (Eq.trans (sym w22 w58) (Eq.symm (congr (sym w22 w10) (Eq.refl w22)))) (rep_l w22 w10))
  have z3_52 : (k c w52) = e := (Eq.trans (Eq.trans (sym c w52) (Eq.symm (congr (Eq.trans (congr (sym w22 c) (Eq.refl d)) (sym w48 d)) (Eq.refl c)))) (mid w22 d c (Eq.trans (sym w22 d) z4_22)))
  have z10_52 : (k w10 w52) = w734 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl w52))) (rotate c a w52 z3_52)) (congr (sym w52 a) (Eq.refl c))) (sym w554 c))
  have z4_52 : (k d w52) = e := (Eq.trans (sym d w52) (rep_l d w48))
  have z14_22 : (k w14 w22) = w214 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w22 w10) (Eq.refl d))) (rotate w22 w10 d (Eq.trans (sym w22 d) z4_22)))) (sym w58 d))
  have z11_14 : (k w11 w14) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k c d)) (sym w10 d))) (fork c w10 d z3_10))
  have z11_214 : (k w11 w214) = w735 := (Eq.trans (Eq.trans (sym w11 w214) (Eq.symm (rotate w11 w58 d (Eq.trans (sym w11 d) z4_11)))) (sym w215 d))
  have z14_52 : (k w14 w52) = w735 := (Eq.trans (Eq.trans (sym w14 w52) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z14_22 (Eq.refl w11))) (rotate w14 w22 w11 (Eq.trans (sym w14 w11) z11_14))) (congr z11_22 (Eq.refl w14))))) (Eq.trans (sym w214 w11) z11_214))
  have z4_734 : (k d w734) = w735 := (Eq.trans (Eq.trans (sym d w734) (Eq.symm (Eq.trans (rotate d w10 w52 z4_52) (congr (Eq.trans (sym w52 w10) z10_52) (Eq.refl d))))) z14_52)
  have z6_52 : (k w6 w52) = e := (Eq.trans (Eq.trans (sym w6 w52) (Eq.symm (congr (Eq.trans (congr (sym w22 c) (Eq.refl d)) (sym w48 d)) (Eq.refl w6)))) (top_pair d w6 c))
  have z6_734 : (k w6 w734) = e := (Eq.trans (Eq.trans (sym w6 w734) (Eq.symm (congr (Eq.trans (congr (sym w52 a) (Eq.refl c)) (sym w554 c)) (Eq.refl w6)))) (path_left w52 w6 c a (Eq.trans (sym w52 w6) z6_52) (Eq.trans (sym w52 c) z3_52) (Eq.trans (sym w6 a) z1_6)))
  have z4_63 : (k d w63) = w214 := (Eq.trans (Eq.trans (sym d w63) (Eq.symm (Eq.trans (nest d w10 w6) (congr (sym w14 w6) (Eq.refl d))))) z14_22)
  have z4_731 : (k d w731) = w735 := (Eq.trans (Eq.trans (sym d w731) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d c) z4_63)) (nest d c w63)) (congr (congr (sym d c) (Eq.refl w63)) (Eq.refl d))))) z11_214)
  have z6_735 : (k w6 w735) = e := (Eq.trans (Eq.trans (sym w6 w735) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w14 w6) (Eq.refl w11)) (sym w63 w11)) (Eq.refl d)) (Eq.trans (sym w731 d) z4_731)) (Eq.refl w6)))) (star w14 w11 d w6 (Eq.trans (sym w14 w11) z11_14) (Eq.trans (sym w14 d) z4_14) (Eq.trans (sym w11 d) z4_11)).1)
  have z22_734 : (k w22 w734) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 d) (Eq.refl w734))) (rotate w6 d w734 z6_734)) (congr (Eq.trans (sym w734 d) z4_734) (Eq.refl w6))) (Eq.trans (sym w735 w6) z6_735))
  have z52_58 : (k w52 w58) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w22 w11) z11_22) (sym w22 w10))) (nest w22 w11 w10)) (congr (Eq.trans (congr (Eq.trans (sym w22 w11) z11_22) (Eq.refl w10)) (Eq.trans (sym w52 w10) z10_52)) (Eq.refl w22))) (Eq.trans (sym w734 w22) z22_734))
  have z22_215 : (k w22 w215) = e := (Eq.trans (Eq.trans (sym w22 w215) (Eq.trans (Eq.trans (Eq.symm (congr (sym w58 w11) (Eq.refl w22))) (rotate w58 w11 w22 (Eq.trans (sym w58 w22) z22_58))) (congr (Eq.trans (sym w22 w11) z11_22) (Eq.refl w58)))) z52_58)
  have z23_58 : (k w23 w58) = e := (Eq.trans (Eq.symm (congr z1_22 (Eq.refl (k w10 w22)))) (fork a w10 w22 z1_10))
  have z6_8 : (k w6 w8) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a b)) (sym w5 b))) (fork a w5 b z1_5))
  have z6_23 : (k w6 w23) = e := (Eq.trans (sym w6 w23) (both z1_6 (Eq.trans (sym w8 w6) z6_8)))
  have z22_61 : (k w22 w61) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k d w6)) (Eq.trans (sym w23 w11) z11_23))) (path d w23 w11 w6 z4_23 z4_11 (Eq.trans (sym w23 w6) z6_23)))
  have z4_614 : (k d w614) = e := (Eq.trans (Eq.trans (sym d w614) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w23 c) (Eq.refl d)) (sym w55 d)) (Eq.refl a)) (sym w61 a)) (Eq.refl c)) (sym w210 c)) (Eq.refl d)))) (adjacent_a w23 d a c (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 a) z1_23)))
  have z21_210 : (k w21 w210) = w625 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 c) (Eq.refl w210))) (rotate w6 c w210 z6_210)) (congr (sym w210 c) (Eq.refl w6))) (Eq.trans (sym w614 w6) z6_614))
  have z4_210 : (k d w210) = e := (Eq.trans (Eq.trans (sym d w210) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl a)) (sym w61 a)) (Eq.refl d)))) (path_left w23 d a w11 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 a) z1_23) z4_11))
  have z21_55 : (k w21 w55) = e := (Eq.trans (Eq.symm (congr (sym w6 c) (sym w23 c))) (fork w6 w23 c z6_23))
  have z61_72 : (k w61 w72) = e := (Eq.trans (Eq.trans (sym w61 w72) (Eq.symm (congr (sym w21 d) (sym w55 d)))) (fork w21 w55 d z21_55))
  have z6_21 : (k w6 w21) = e := (Eq.trans (Eq.trans (sym w6 w21) (Eq.symm (congr (sym w6 c) (Eq.refl w6)))) (rep_l w6 c))
  have z22_72 : (k w22 w72) = e := (Eq.trans (Eq.symm (congr (sym w6 d) (sym w21 d))) (fork w6 w21 d z6_21))
  have z23_470 : (k w23 w470) = e := (Eq.trans (Eq.symm (congr (Eq.trans (sym w22 a) z1_22) (sym w72 a))) (fork w22 w72 a z22_72))
  have z3_21 : (k c w21) = e := (Eq.trans (sym c w21) (rep_l c w6))
  have z11_72 : (k w11 w72) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k c d)) (sym w21 d))) (fork c w21 d z3_21))
  have z4_72 : (k d w72) = e := (Eq.trans (sym d w72) (rep_l d w21))
  have z5_544 : (k w5 w544) = e := (Eq.trans (Eq.trans (sym w5 w544) (Eq.symm (congr (Eq.trans (congr (sym w72 a) (Eq.refl w11)) (sym w470 w11)) (sym d a)))) (star w72 w11 d a (Eq.trans (sym w72 w11) z11_72) (Eq.trans (sym w72 d) z4_72) (Eq.trans (sym w11 d) z4_11)).2)
  have z8_544 : (k w8 w544) = w567 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w544 b) (Eq.refl w5))) (rotate w544 b w5 (Eq.trans (sym w544 w5) z5_544))) (congr (sym w5 b) (Eq.refl w544)))) (sym w547 w5))
  have z1_544 : (k a w544) = e := (Eq.trans (Eq.trans (sym a w544) (Eq.symm (congr (Eq.trans (congr (sym w72 a) (Eq.refl w11)) (sym w470 w11)) (Eq.refl a)))) (mid w72 w11 a (Eq.trans (sym w72 w11) z11_72)))
  have z23_544 : (k w23 w544) = w840 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w544 w8) z8_544) (Eq.refl a))) (rotate w544 w8 a (Eq.trans (sym w544 a) z1_544)))) (sym w567 a))
  have z61_470 : (k w61 w470) = w840 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w470 w11) (Eq.refl w23))) (rotate w470 w11 w23 (Eq.trans (sym w470 w23) z23_470))) (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl w470)))) (Eq.trans (sym w544 w23) z23_544))
  have z72_210 : (k w72 w210) = w840 := (Eq.trans (Eq.trans (sym w72 w210) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w72 a) (Eq.refl w61))) (rotate w72 a w61 (Eq.trans (sym w72 w61) z61_72))) (congr (sym w61 a) (Eq.refl w72))))) (Eq.trans (sym w470 w61) z61_470))
  have z4_625 : (k d w625) = w840 := (Eq.trans (Eq.trans (sym d w625) (Eq.symm (Eq.trans (rotate d w21 w210 z4_210) (congr (Eq.trans (sym w210 w21) z21_210) (Eq.refl d))))) z72_210)
  have z22_614 : (k w22 w614) = w840 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w614 w6) z6_614) (Eq.refl d))) (rotate w614 w6 d (Eq.trans (sym w614 d) z4_614)))) (Eq.trans (sym w625 d) z4_625))
  have z58_61 : (k w58 w61) = w840 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w61 w10) z10_61) (Eq.refl w22))) (rotate w61 w10 w22 (Eq.trans (sym w61 w22) z22_61))) (congr (sym w22 w10) (Eq.refl w61)))) (Eq.trans (sym w614 w22) z22_614))
  have z23_215 : (k w23 w215) = w840 := (Eq.trans (Eq.trans (sym w23 w215) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl w58))) (rotate w23 w11 w58 z23_58)) (congr (sym w58 w11) (Eq.refl w23))))) (Eq.trans (sym w61 w58) z58_61))
  have z22_729 : (k w22 w729) = w840 := (Eq.trans (Eq.trans (sym w22 w729) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w22 a) z1_22) (Eq.refl w215))) (rotate w22 a w215 z22_215)) (congr (sym w215 a) (Eq.refl w22))))) z23_215)
  have z3_11 : (k c w11) = e := (Eq.trans (sym c w11) (rep_l c d))
  have z11_48 : (k w11 w48) = e := (Eq.trans (Eq.symm (congr (sym d c) (sym w22 c))) (fork d w22 c z4_22))
  have h5471 : H w840 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (congr (sym c a) (Eq.refl w22)) (Eq.refl w11)) (sym w58 w11)) (Eq.refl a)) (sym w215 a)) (Eq.refl w22)) (Eq.trans (sym w729 w22) z22_729)) (lift_eq (Eq.symm (class_two c w22 w11 a z3_11 (Eq.trans (sym w48 w11) z11_48) (Eq.trans (congr (Eq.trans (sym w22 w11) z11_22) (Eq.refl c)) (Eq.trans (sym w52 c) z3_52))).2.1) hz))
  have h2053 : H w625 := cov w625 (lift_eq (Eq.symm (Eq.trans (sym w625 a) z1_625)) hz) (lift_eq (Eq.symm (Eq.trans (sym w625 b) z2_625)) hz) (lift_eq (Eq.symm (Eq.trans (sym w625 c) z3_625)) hz) (lift_eq (Eq.symm (Eq.trans (sym w625 d) z4_625)) h5471)
  have z2_619 : (k b w619) = e := (Eq.trans (sym b w619) (rep_l b w614))
  have z5_38 : (k w5 w38) = e := (Eq.trans (Eq.symm (congr (sym d a) (sym w11 a))) (fork d w11 a z4_11))
  have z8_38 : (k w8 w38) = w206 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl w38))) (rotate w5 b w38 z5_38)) (congr (sym w38 b) (Eq.refl w5))) (sym w203 w5))
  have z1_38 : (k a w38) = e := (Eq.trans (sym a w38) (rep_l a w11))
  have z23_38 : (k w23 w38) = w210 := (Eq.trans (Eq.trans (nest a w8 w11) (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl a))) (sym w61 a))
  have z1_206 : (k a w206) = w210 := (Eq.trans (Eq.trans (sym a w206) (Eq.symm (Eq.trans (rotate a w8 w38 z1_38) (congr (Eq.trans (sym w38 w8) z8_38) (Eq.refl a))))) z23_38)
  have z2_210 : (k b w210) = e := (Eq.trans (Eq.trans (sym b w210) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w38 b) (Eq.refl w5)) (sym w203 w5)) (Eq.refl a)) (Eq.trans (sym w206 a) z1_206)) (Eq.refl b)))) (star w38 w5 a b (Eq.trans (sym w38 w5) z5_38) (Eq.trans (sym w38 a) z1_38) (Eq.trans (sym w5 a) z1_5)).1)
  have z3_619 : (k c w619) = e := (Eq.trans (Eq.trans (sym c w619) (Eq.symm (congr (Eq.trans (congr (sym w210 c) (Eq.refl b)) (sym w614 b)) (Eq.refl c)))) (mid w210 b c (Eq.trans (sym w210 b) z2_210)))
  have z9_210 : (k w9 w210) = w619 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w210 c) (Eq.refl b))) (rotate w210 c b (Eq.trans (sym w210 b) z2_210)))) (sym w614 b))
  have z18_210 : (k w18 w210) = w668 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w210 w9) z9_210) (Eq.refl d))) (rotate w210 w9 d (Eq.trans (sym w210 d) z4_210)))) (sym w619 d))
  have z18_61 : (k w18 w61) = e := (Eq.trans (Eq.symm (congr (sym w9 d) (sym w55 d))) (fork w9 w55 d z9_55))
  have z1_668 : (k a w668) = e := (Eq.trans (Eq.trans (sym a w668) (Eq.symm (congr (Eq.trans (congr (sym w61 a) (Eq.refl w18)) (Eq.trans (sym w210 w18) z18_210)) (Eq.refl a)))) (mid w61 w18 a (Eq.trans (sym w61 w18) z18_61)))
  have z2_668 : (k b w668) = e := (Eq.trans (Eq.trans (sym b w668) (Eq.symm (congr (Eq.trans (congr (sym w614 b) (Eq.refl d)) (sym w619 d)) (Eq.refl b)))) (mid w614 d b (Eq.trans (sym w614 d) z4_614)))
  have z7_614 : (k w7 w614) = w668 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w614 b) (Eq.refl d))) (rotate w614 b d (Eq.trans (sym w614 d) z4_614))) (congr (sym d b) (Eq.refl w614)))) (sym w619 d))
  have z7_210 : (k w7 w210) = e := (both z2_210 z4_210)
  have z3_668 : (k c w668) = e := (Eq.trans (Eq.trans (sym c w668) (Eq.symm (congr (Eq.trans (congr (sym w210 c) (Eq.refl w7)) (Eq.trans (sym w614 w7) z7_614)) (Eq.refl c)))) (mid w210 w7 c (Eq.trans (sym w210 w7) z7_210)))
  have z4_668 : (k d w668) = e := (Eq.trans (sym d w668) (rep_l d w619))
  have h2068 : H w668 := cov w668 (lift_eq (Eq.symm (Eq.trans (sym w668 a) z1_668)) hz) (lift_eq (Eq.symm (Eq.trans (sym w668 b) z2_668)) hz) (lift_eq (Eq.symm (Eq.trans (sym w668 c) z3_668)) hz) (lift_eq (Eq.symm (Eq.trans (sym w668 d) z4_668)) hz)
  have h802 : H w619 := cov w619 (lift_eq (Eq.symm (sym w619 a)) h2053) (lift_eq (Eq.symm (Eq.trans (sym w619 b) z2_619)) hz) (lift_eq (Eq.symm (Eq.trans (sym w619 c) z3_619)) hz) (lift_eq (Eq.symm (sym w619 d)) h2068)
  have z3_614 : (k c w614) = e := (Eq.trans (sym c w614) (rep_l c w210))
  have h395 : H w614 := cov w614 (lift_eq (Eq.symm (Eq.trans (sym w614 a) z1_614)) hz) (lift_eq (Eq.symm (sym w614 b)) h802) (lift_eq (Eq.symm (Eq.trans (sym w614 c) z3_614)) hz) (lift_eq (Eq.symm (Eq.trans (sym w614 d) z4_614)) hz)
  have z1_146 : (k a w146) = e := (Eq.trans (Eq.trans (sym a w146) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym c a) (Eq.refl d)) (sym w10 d)) (Eq.refl c)) (sym w14 c)) (Eq.refl a)))) (top_pair c a d))
  have z4_146 : (k d w146) = e := (Eq.trans (Eq.trans (sym d w146) (Eq.symm (congr (Eq.trans (congr (sym w10 d) (Eq.refl c)) (sym w14 c)) (Eq.refl d)))) (mid w10 c d (Eq.trans (sym w10 c) z3_10)))
  have z23_146 : (k w23 w146) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22)) (Eq.refl w146))) (path_middle a w146 w6 d z1_146 z1_6 (Eq.trans (sym w146 d) z4_146)))
  have h374 : H w218 := (lift_eq (Eq.trans (congr z14_23 (Eq.refl c)) (sym w216 c)) (hall w23 c w14 (lift_eq (Eq.symm (Eq.trans (congr (sym w23 c) (Eq.refl w14)) (Eq.trans (sym w55 w14) z14_55))) h395) (lift_eq (Eq.symm (Eq.trans (sym w146 w23) z23_146)) hz)))
  have z4_216 : (k d w216) = e := (Eq.trans (sym d w216) (rep_l d w59))
  have h167 : H w216 := cov w216 (lift_eq (Eq.symm (Eq.trans (sym w216 a) z1_216)) hz) (lift_eq (Eq.symm (sym w216 b)) h371) (lift_eq (Eq.symm (sym w216 c)) h374) (lift_eq (Eq.symm (Eq.trans (sym w216 d) z4_216)) hz)
  have h66 : H w59 := cov w59 (lift_eq (Eq.symm (Eq.trans (sym w59 a) z1_59)) hz) (lift_eq (Eq.symm (sym w59 b)) h161) (lift_eq (Eq.symm (Eq.trans (sym w59 c) z3_59)) hz) (lift_eq (Eq.symm (sym w59 d)) h167)
  have z1_71 : (k a w71) = w101 := (Eq.trans (Eq.trans (sym a w71) (Eq.trans (Eq.symm (congr (sym w17 w8) (Eq.refl a))) (rotate w17 w8 a (Eq.trans (sym w17 a) z1_17)))) (Eq.trans (sym w23 w17) z17_23))
  have z8_21 : (k w8 w21) = w90 := (Eq.trans (Eq.trans (sym w8 w21) (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 c) (Eq.refl w8))) (rotate w6 c w8 z6_8)) (congr (sym w8 c) (Eq.refl w6)))) (sym w34 w6))
  have z1_41 : (k a w41) = e := (Eq.trans (sym a w41) (rep_l a w34))
  have z6_41 : (k w6 w41) = w422 := (Eq.trans (nest a b w34) (sym w90 a))
  have z1_392 : (k a w392) = w422 := (Eq.trans (Eq.trans (sym a w392) (Eq.trans (Eq.symm (congr (sym w41 b) (Eq.refl a))) (rotate w41 b a (Eq.trans (sym w41 a) z1_41)))) z6_41)
  have h204 : H w422 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w5 b) (Eq.refl c)) (sym w8 c)) (Eq.refl a)) (sym w34 a)) (Eq.refl b)) (sym w41 b)) (Eq.refl a)) (Eq.trans (sym w392 a) z1_392)) (b₂_base a d b c (b₂ a d b c (fun w l1 l2 l3 l4 => cov w l1 l3 l4 l2))))
  have h173 : H w101 := (lift_eq (Eq.symm (Eq.trans (Eq.trans (Eq.symm (Eq.trans (congr (Eq.trans (congr (sym w9 a) (Eq.refl w8)) (sym w17 w8)) (Eq.refl a)) (Eq.trans (sym w71 a) z1_71))) (class_two b a w8 c z2_8 (Eq.trans (congr (sym b a) (Eq.refl w8)) z6_8) (Eq.trans (sym w23 b) z2_23)).2.2) (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym b a) (Eq.refl c)) (sym w6 c)) (Eq.refl w8)) (Eq.trans (sym w21 w8) z8_21)) (Eq.refl a)) (sym w90 a)))) h204)
  have z2_69 : (k b w69) = e := (Eq.trans (sym b w69) (rep_l b w55))
  have z1_643 : (k a w643) = e := (Eq.trans (sym a w643) (rep_l a w115))
  have z4_18 : (k d w18) = e := (Eq.trans (sym d w18) (rep_l d w9))
  have z5_106 : (k w5 w106) = e := (Eq.trans (Eq.symm (congr (sym d a) (sym w18 a))) (fork d w18 a z4_18))
  have z8_106 : (k w8 w106) = w639 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl w106))) (rotate w5 b w106 z5_106)) (congr (sym w106 b) (Eq.refl w5))) (sym w636 w5))
  have z1_106 : (k a w106) = e := (Eq.trans (sym a w106) (rep_l a w18))
  have z18_23 : (k w18 w23) = w115 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl d))) (rotate w23 w9 d (Eq.trans (sym w23 d) z4_23)))) (sym w69 d))
  have z23_106 : (k w23 w106) = w643 := (Eq.trans (Eq.trans (nest a w8 w18) (congr (Eq.trans (sym w23 w18) z18_23) (Eq.refl a))) (sym w115 a))
  have z1_639 : (k a w639) = w643 := (Eq.trans (Eq.trans (sym a w639) (Eq.symm (Eq.trans (rotate a w8 w106 z1_106) (congr (Eq.trans (sym w106 w8) z8_106) (Eq.refl a))))) z23_106)
  have z2_643 : (k b w643) = e := (Eq.trans (Eq.trans (sym b w643) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w106 b) (Eq.refl w5)) (sym w636 w5)) (Eq.refl a)) (Eq.trans (sym w639 a) z1_639)) (Eq.refl b)))) (star w106 w5 a b (Eq.trans (sym w106 w5) z5_106) (Eq.trans (sym w106 a) z1_106) (Eq.trans (sym w5 a) z1_5)).1)
  have z1_857 : (k a w857) = e := (Eq.trans (sym a w857) (rep_l a w847))
  have z2_115 : (k b w115) = e := (Eq.trans (Eq.trans (sym b w115) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl d)) (sym w69 d)) (Eq.refl b)))) (path_left w23 b d w9 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w23 d) z4_23) z2_9))
  have z6_115 : (k w6 w115) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym b a) (Eq.refl w115))) (rotate b a w115 z2_115)) (congr (sym w115 a) (Eq.refl b))) (Eq.trans (sym w643 b) z2_643))
  have z2_198 : (k b w198) = e := (Eq.trans (Eq.trans (sym b w198) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl d)) (sym w69 d)) (Eq.refl c)) (sym w115 c)) (Eq.refl b)))) (adjacent_a w23 b d c (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w23 d) z4_23)))
  have z6_198 : (k w6 w198) = w929 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym b a) (Eq.refl w198))) (rotate b a w198 z2_198)) (congr (sym w198 a) (Eq.refl b))) (sym w927 b))
  have z21_115 : (k w21 w115) = w929 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 c) (Eq.refl w115))) (rotate w6 c w115 z6_115)) (congr (sym w115 c) (Eq.refl w6))) (Eq.trans (sym w198 w6) z6_198))
  have z1_929 : (k a w929) = e := (Eq.trans (Eq.trans (sym a w929) (Eq.symm (congr (Eq.trans (congr (sym w198 a) (Eq.refl b)) (sym w927 b)) (Eq.refl a)))) (mid w198 b a (Eq.trans (sym w198 b) z2_198)))
  have z23_57 : (k w23 w57) = e := (Eq.trans (Eq.trans (sym w23 w57) (Eq.symm (congr (Eq.trans (congr (sym w10 b) (Eq.refl a)) (Eq.trans (sym w28 a) z1_28)) (Eq.refl w23)))) (path_middle a w23 w10 b z1_23 z1_10 (Eq.trans (sym w23 b) z2_23)))
  have z3_57 : (k c w57) = e := (Eq.trans (Eq.trans (sym c w57) (Eq.symm (congr (Eq.trans (congr (sym w6 c) (Eq.refl a)) (sym w21 a)) (Eq.refl c)))) (mid w6 a c (Eq.trans (sym w6 a) z1_6)))
  have z9_57 : (k w9 w57) = e := (both z2_57 z3_57)
  have z57_115 : (k w57 w115) = e := (Eq.trans (Eq.trans (sym w57 w115) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl d)) (sym w69 d)) (Eq.refl w57)))) (path_left w23 w57 d w9 z23_57 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w57 w9) z9_57)))
  have z6_643 : (k w6 w643) = e := (Eq.trans (sym w6 w643) (both z1_6 (Eq.trans (sym w115 w6) z6_115)))
  have z9_115 : (k w9 w115) = e := (Eq.trans (Eq.trans (sym w9 w115) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl d)) (sym w69 d)) (Eq.refl w9)))) (mid w23 d w9 (Eq.trans (sym w23 d) z4_23)))
  have z17_69 : (k w17 w69) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a w9)) (Eq.trans (sym w23 w9) z9_23))) (fork a w23 w9 z1_23))
  have z23_30 : (k w23 w30) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22)) (sym w17 d))) (star w6 a w17 d (Eq.trans (sym w6 a) z1_6) z6_17 z1_17).2)
  have z1_868 : (k a w868) = e := (Eq.trans (Eq.trans (sym a w868) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w9 a) (Eq.refl d)) (sym w17 d)) (Eq.refl w9)) (sym w30 w9)) (Eq.refl a)))) (top_pair w9 a d))
  have z9_17 : (k w9 w17) = e := (Eq.trans (Eq.trans (sym w9 w17) (Eq.symm (congr (sym w9 a) (Eq.refl w9)))) (rep_l w9 a))
  have z4_868 : (k d w868) = e := (Eq.trans (Eq.trans (sym d w868) (Eq.symm (congr (Eq.trans (congr (sym w17 d) (Eq.refl w9)) (sym w30 w9)) (Eq.refl d)))) (mid w17 w9 d (Eq.trans (sym w17 w9) z9_17)))
  have z23_868 : (k w23 w868) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22)) (Eq.refl w868))) (path_middle a w868 w6 d z1_868 z1_6 (Eq.trans (sym w868 d) z4_868)))
  have z30_69 : (k w30 w69) = e := (Eq.trans (Eq.trans (sym w30 w69) (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl w30))) (rotate w23 w9 w30 z23_30)) (congr (sym w30 w9) (Eq.refl w23)))) (Eq.trans (sym w868 w23) z23_868))
  have z17_115 : (k w17 w115) = e := (Eq.trans (Eq.trans (sym w17 w115) (Eq.trans (Eq.trans (Eq.symm (congr (sym w69 d) (Eq.refl w17))) (rotate w69 d w17 (Eq.trans (sym w69 w17) z17_69))) (congr (sym w17 d) (Eq.refl w69)))) z30_69)
  have z9_643 : (k w9 w643) = e := (Eq.trans (Eq.trans (sym w9 w643) (Eq.trans (Eq.trans (Eq.symm (congr (sym w115 a) (Eq.refl w9))) (rotate w115 a w9 (Eq.trans (sym w115 w9) z9_115))) (congr (sym w9 a) (Eq.refl w115)))) z17_115)
  have z2_847 : (k b w847) = e := (Eq.trans (Eq.trans (sym b w847) (Eq.trans (Eq.symm (congr (sym w643 c) (Eq.refl b))) (rotate w643 c b (Eq.trans (sym w643 b) z2_643)))) z9_643)
  have z6_847 : (k w6 w847) = w950 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w847 a) (Eq.refl b))) (rotate w847 a b (Eq.trans (sym w847 b) z2_847))) (congr (sym b a) (Eq.refl w847)))) (sym w857 b))
  have z21_643 : (k w21 w643) = w950 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w643 c) (Eq.refl w6))) (rotate w643 c w6 (Eq.trans (sym w643 w6) z6_643))) (congr (sym w6 c) (Eq.refl w643)))) (Eq.trans (sym w847 w6) z6_847))
  have h5320 : H w950 := (lift_eq (Eq.trans (sym w643 w21) z21_643) (hall w115 w21 a (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w115 w21) z21_115) (Eq.refl a)) (Eq.trans (sym w929 a) z1_929))) hz) (lift_eq (Eq.symm (Eq.trans (congr (sym w21 a) (Eq.refl w115)) z57_115)) hz)))
  have z3_857 : (k c w857) = e := (Eq.trans (Eq.trans (sym c w857) (Eq.symm (congr (Eq.trans (congr (sym w643 c) (Eq.refl a)) (sym w847 a)) (Eq.refl c)))) (mid w643 a c (Eq.trans (sym w643 a) z1_643)))
  have z4_643 : (k d w643) = e := (Eq.trans (Eq.trans (sym d w643) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w18) z18_23) (Eq.refl a)) (sym w115 a)) (Eq.refl d)))) (path_left w23 d a w18 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 a) z1_23) z4_18))
  have z11_643 : (k w11 w643) = w964 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w643 c) (Eq.refl d))) (rotate w643 c d (Eq.trans (sym w643 d) z4_643))) (congr (sym d c) (Eq.refl w643)))) (sym w847 d))
  have z11_115 : (k w11 w115) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k c d)) (sym w69 d))) (fork c w69 d z3_69))
  have z1_964 : (k a w964) = e := (Eq.trans (Eq.trans (sym a w964) (Eq.symm (congr (Eq.trans (congr (sym w115 a) (Eq.refl w11)) (Eq.trans (sym w643 w11) z11_643)) (Eq.refl a)))) (mid w115 w11 a (Eq.trans (sym w115 w11) z11_115)))
  have z5_115 : (k w5 w115) = e := (Eq.trans (Eq.symm (congr (sym d a) (Eq.trans (sym w23 w18) z18_23))) (path d w23 w18 a z4_23 z4_18 (Eq.trans (sym w23 a) z1_23)))
  have z4_198 : (k d w198) = e := (Eq.trans (Eq.trans (sym d w198) (Eq.symm (congr (Eq.trans (congr (sym w69 d) (Eq.refl c)) (sym w115 c)) (Eq.refl d)))) (mid w69 c d (Eq.trans (sym w69 c) z3_69)))
  have z5_198 : (k w5 w198) = w965 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w198))) (rotate d a w198 z4_198)) (congr (sym w198 a) (Eq.refl d))) (sym w927 d))
  have z12_115 : (k w12 w115) = w965 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w115))) (rotate w5 c w115 z5_115)) (congr (sym w115 c) (Eq.refl w5))) (Eq.trans (sym w198 w5) z5_198))
  have z1_965 : (k a w965) = e := (Eq.trans (Eq.trans (sym a w965) (Eq.symm (congr (Eq.trans (congr (sym w198 a) (Eq.refl d)) (sym w927 d)) (Eq.refl a)))) (mid w198 d a (Eq.trans (sym w198 d) z4_198)))
  have z1_15 : (k a w15) = e := (Eq.trans (sym a w15) (rep_l a w12))
  have z15_23 : (k w15 w23) = e := (Eq.trans (Eq.trans (sym w15 w23) (Eq.symm (congr (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22)) (Eq.refl w15)))) (path_middle a w15 w6 d z1_15 z1_6 (Eq.trans (sym w15 d) z4_15)))
  have z3_15 : (k c w15) = e := (Eq.trans (Eq.trans (sym c w15) (Eq.symm (congr (Eq.trans (congr (sym w5 c) (Eq.refl a)) (sym w12 a)) (Eq.refl c)))) (mid w5 a c (Eq.trans (sym w5 a) z1_5)))
  have z15_69 : (k w15 w69) = e := (Eq.trans (Eq.trans (sym w15 w69) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl w15)))) (path_left w23 w15 b c (Eq.trans (sym w23 w15) z15_23) (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w15 c) z3_15)))
  have z15_115 : (k w15 w115) = e := (Eq.trans (sym w15 w115) (both z4_15 (Eq.trans (sym w69 w15) z15_69)))
  have z5_643 : (k w5 w643) = e := (Eq.trans (sym w5 w643) (both z1_5 (Eq.trans (sym w115 w5) z5_115)))
  have z12_643 : (k w12 w643) = w993 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w643 c) (Eq.refl w5))) (rotate w643 c w5 (Eq.trans (sym w643 w5) z5_643))) (congr (sym w5 c) (Eq.refl w643)))) (sym w847 w5))
  have h14122 : H w993 := (lift_eq (Eq.trans (sym w643 w12) z12_643) (hall w115 w12 a (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w115 w12) z12_115) (Eq.refl a)) (Eq.trans (sym w965 a) z1_965))) hz) (lift_eq (Eq.symm (Eq.trans (congr (sym w12 a) (Eq.refl w115)) z15_115)) hz)))
  have h5346 : H w1013 := (lift_eq (sym w857 d) (hall w847 d a (lift_eq (Eq.symm (Eq.trans (congr (sym w847 d) (Eq.refl a)) (Eq.trans (sym w964 a) z1_964))) hz) (lift_eq (Eq.symm (congr (sym d a) (Eq.refl w847))) h14122)))
  have h1991 : H w857 := cov w857 (lift_eq (Eq.symm (Eq.trans (sym w857 a) z1_857)) hz) (lift_eq (Eq.symm (sym w857 b)) h5320) (lift_eq (Eq.symm (Eq.trans (sym w857 c) z3_857)) hz) (lift_eq (Eq.symm (sym w857 d)) h5346)
  have z3_847 : (k c w847) = e := (Eq.trans (sym c w847) (rep_l c w643))
  have z11_18 : (k w11 w18) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k c d)) (sym w9 d))) (fork c w9 d z3_9))
  have z18_38 : (k w18 w38) = w627 := (Eq.trans (Eq.trans (sym w18 w38) (Eq.trans (Eq.trans (Eq.symm (congr (sym w11 a) (Eq.refl w18))) (rotate w11 a w18 z11_18)) (congr (sym w18 a) (Eq.refl w11)))) (sym w106 w11))
  have z5_627 : (k w5 w627) = e := (Eq.trans (Eq.trans (sym w5 w627) (Eq.symm (congr (Eq.trans (congr (sym w18 a) (Eq.refl w11)) (sym w106 w11)) (sym d a)))) (star w18 w11 d a (Eq.trans (sym w18 w11) z11_18) (Eq.trans (sym w18 d) z4_18) (Eq.trans (sym w11 d) z4_11)).2)
  have z8_627 : (k w8 w627) = w1113 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl w627))) (rotate w5 b w627 z5_627)) (congr (sym w627 b) (Eq.refl w5))) (sym w1110 w5))
  have z1_627 : (k a w627) = e := (Eq.trans (Eq.trans (sym a w627) (Eq.symm (congr (Eq.trans (congr (sym w18 a) (Eq.refl w11)) (sym w106 w11)) (Eq.refl a)))) (mid w18 w11 a (Eq.trans (sym w18 w11) z11_18)))
  have z23_627 : (k w23 w627) = w1116 := (Eq.trans (Eq.trans (rotate a w8 w627 z1_627) (congr (Eq.trans (sym w627 w8) z8_627) (Eq.refl a))) (sym w1113 a))
  have z1_1116 : (k a w1116) = e := (Eq.trans (sym a w1116) (rep_l a w1113))
  have z2_1116 : (k b w1116) = e := (Eq.trans (Eq.trans (sym b w1116) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w627 b) (Eq.refl w5)) (sym w1110 w5)) (Eq.refl a)) (sym w1113 a)) (Eq.refl b)))) (star w627 w5 a b (Eq.trans (sym w627 w5) z5_627) (Eq.trans (sym w627 a) z1_627) (Eq.trans (sym w5 a) z1_5)).1)
  have z3_626 : (k c w626) = e := (Eq.trans (sym c w626) (rep_l c w106))
  have z11_626 : (k w11 w626) = w1109 := (Eq.trans (Eq.trans (sym w11 w626) (Eq.symm (rotate w11 w106 c (Eq.trans (sym w11 c) z3_11)))) (sym w627 c))
  have z3_966 : (k c w966) = w1109 := (Eq.trans (Eq.trans (sym c w966) (Eq.symm (Eq.trans (rotate c d w626 z3_626) (congr (sym w626 d) (Eq.refl c))))) z11_626)
  have h4567 : H w1109 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym c b) (Eq.refl d)) (sym w9 d)) (Eq.refl a)) (sym w18 a)) (Eq.refl c)) (sym w106 c)) (Eq.refl d)) (sym w626 d)) (Eq.refl c)) (Eq.trans (sym w966 c) z3_966)) (b₂_base c b d a (b₂ c b d a (fun w l1 l2 l3 l4 => cov w l4 l2 l1 l3))))
  have h27149 : H w1137 := (lift_eq (sym w1109 w23) (child w1109 w23 h4567))
  have z55_627 : (k w55 w627) = w1117 := (Eq.trans (Eq.trans (sym w55 w627) (Eq.symm (rotate w55 w106 w11 (Eq.trans (sym w55 w11) z11_55)))) (sym w644 w11))
  have z9_61 : (k w9 w61) = w615 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c b) (Eq.refl w61))) (rotate c b w61 z3_61)) (congr (sym w61 b) (Eq.refl c))) (sym w197 c))
  have z18_55 : (k w18 w55) = w615 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w55 d) (Eq.refl w9))) (rotate w55 d w9 (Eq.trans (sym w55 w9) z9_55))) (congr (sym w9 d) (Eq.refl w55)))) (Eq.trans (sym w61 w9) z9_61))
  have z10_11 : (k w10 w11) = w146 := (Eq.trans (Eq.trans (sym w10 w11) (Eq.symm (Eq.trans (Eq.symm (congr (sym w10 d) (Eq.refl c))) (rotate w10 d c (Eq.trans (sym w10 c) z3_10))))) (sym w14 c))
  have z3_38 : (k c w38) = w146 := (Eq.trans (Eq.trans (sym c w38) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl w11))) (rotate c a w11 z3_11)) (congr (sym w11 a) (Eq.refl c))))) z10_11)
  have z38_61 : (k w38 w61) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a w11)) (Eq.trans (sym w23 w11) z11_23))) (fork a w23 w11 z1_23))
  have z11_50 : (k w11 w50) = e := (Eq.trans (Eq.trans (sym w11 w50) (Eq.symm (congr (sym w11 b) (Eq.refl w11)))) (rep_l w11 b))
  have z38_50 : (k w38 w50) = w1099 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w11 a) (Eq.refl w50))) (rotate w11 a w50 z11_50)) (congr (sym w50 a) (Eq.refl w11))) (sym w191 w11))
  have z11_203 : (k w11 w203) = w1099 := (Eq.trans (Eq.trans (sym w11 w203) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w11 a) (sym w11 b))) (nest w11 a b)) (congr (Eq.trans (congr (sym w11 a) (Eq.refl b)) (sym w38 b)) (Eq.refl w11))))) z38_50)
  have z23_203 : (k w23 w203) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (sym w38 b))) (star w5 a w38 b (Eq.trans (sym w5 a) z1_5) z5_38 z1_38).2)
  have z1_1099 : (k a w1099) = e := (Eq.trans (Eq.trans (sym a w1099) (Eq.symm (congr (Eq.trans (congr (sym w50 a) (Eq.refl w11)) (sym w191 w11)) (Eq.refl a)))) (mid w50 w11 a (Eq.trans (sym w50 w11) z11_50)))
  have z2_1099 : (k b w1099) = e := (Eq.trans (Eq.trans (sym b w1099) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w11 b) (Eq.refl a)) (sym w50 a)) (Eq.refl w11)) (sym w191 w11)) (Eq.refl b)))) (top_pair w11 b a))
  have z23_1099 : (k w23 w1099) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl w1099))) (path_middle a w1099 w5 b z1_1099 z1_5 (Eq.trans (sym w1099 b) z2_1099)))
  have z61_203 : (k w61 w203) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl w203))) (rotate w23 w11 w203 z23_203)) (congr (Eq.trans (sym w203 w11) z11_203) (Eq.refl w23))) (Eq.trans (sym w1099 w23) z23_1099))
  have z38_197 : (k w38 w197) = e := (Eq.trans (Eq.trans (sym w38 w197) (Eq.trans (Eq.trans (Eq.symm (congr (sym w61 b) (Eq.refl w38))) (rotate w61 b w38 (Eq.trans (sym w61 w38) z38_61))) (congr (sym w38 b) (Eq.refl w61)))) (Eq.trans (sym w203 w61) z61_203))
  have z11_146 : (k w11 w146) = e := (Eq.trans (sym w11 w146) (both z3_11 (Eq.trans (sym w14 w11) z11_14)))
  have z146_197 : (k w146 w197) = e := (Eq.trans (Eq.trans (sym w146 w197) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl b)) (sym w61 b)) (Eq.refl w146)))) (path_left w23 w146 b w11 z23_146 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w146 w11) z11_146)))
  have z38_615 : (k w38 w615) = e := (Eq.trans (Eq.trans (sym w38 w615) (Eq.trans (Eq.trans (Eq.symm (congr (sym w197 c) (Eq.refl w38))) (rotate w197 c w38 (Eq.trans (sym w197 w38) z38_197))) (congr (Eq.trans (sym w38 c) z3_38) (Eq.refl w197)))) z146_197)
  have z11_59 : (k w11 w59) = w218 := (Eq.trans (Eq.trans (rotate c d w59 z3_59) (congr (sym w59 d) (Eq.refl c))) (sym w216 c))
  have z38_55 : (k w38 w55) = w218 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w11 a) (Eq.refl w55))) (rotate w11 a w55 z11_55)) (congr (sym w55 a) (Eq.refl w11))) (Eq.trans (sym w59 w11) z11_59))
  have z9_218 : (k w9 w218) = w1083 := (Eq.trans (Eq.trans (sym w9 w218) (Eq.symm (rotate w9 w216 c (Eq.trans (sym w9 c) z3_9)))) (sym w1073 c))
  have z4_218 : (k d w218) = e := (Eq.trans (Eq.trans (sym d w218) (Eq.symm (congr (Eq.trans (congr (sym w59 d) (Eq.refl c)) (sym w216 c)) (Eq.refl d)))) (mid w59 c d (Eq.trans (sym w59 c) z3_59)))
  have z18_218 : (k w18 w218) = w1101 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w218 w9) z9_218) (Eq.refl d))) (rotate w218 w9 d (Eq.trans (sym w218 d) z4_218)))) (sym w1083 d))
  have z7_218 : (k w7 w218) = w1098 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w218 b) (Eq.refl d))) (rotate w218 b d (Eq.trans (sym w218 d) z4_218))) (congr (sym d b) (Eq.refl w218)))) (sym w1082 d))
  have z7_216 : (k w7 w216) = e := (Eq.trans (Eq.symm (congr (sym d b) (Eq.trans (sym w23 w14) z14_23))) (path d w23 w14 b z4_23 z4_14 (Eq.trans (sym w23 b) z2_23)))
  have z3_1098 : (k c w1098) = e := (Eq.trans (Eq.trans (sym c w1098) (Eq.symm (congr (Eq.trans (congr (sym w216 c) (Eq.refl w7)) (Eq.trans (sym w218 w7) z7_218)) (Eq.refl c)))) (mid w216 w7 c (Eq.trans (sym w216 w7) z7_216)))
  have z11_216 : (k w11 w216) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k c d)) (sym w59 d))) (fork c w59 d z3_59))
  have z11_218 : (k w11 w218) = e := (Eq.trans (sym w11 w218) (both z3_11 (Eq.trans (sym w216 w11) z11_216)))
  have z50_218 : (k w50 w218) = w1100 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w11 b) z11_59)) (nest w11 b w59)) (congr (congr (sym w11 b) (Eq.refl w59)) (Eq.refl w11))) (sym w1057 w11))
  have z11_1082 : (k w11 w1082) = w1100 := (Eq.trans (Eq.trans (sym w11 w1082) (Eq.trans (Eq.trans (Eq.symm (congr (sym w218 b) (Eq.refl w11))) (rotate w218 b w11 (Eq.trans (sym w218 w11) z11_218))) (congr (sym w11 b) (Eq.refl w218)))) z50_218)
  have z4_542 : (k d w542) = e := (Eq.trans (Eq.trans (sym d w542) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w14) z14_23) (Eq.refl b)) (sym w216 b)) (Eq.refl d)))) (path_left w23 d b w14 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 b) z2_23) z4_14))
  have z11_542 : (k w11 w542) = w1081 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym d c) (Eq.refl w542))) (rotate d c w542 z4_542)) (congr (sym w542 c) (Eq.refl d))) (sym w1080 d))
  have z50_216 : (k w50 w216) = w1081 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w11 b) (Eq.refl w216))) (rotate w11 b w216 z11_216)) (congr (sym w216 b) (Eq.refl w11))) (Eq.trans (sym w542 w11) z11_542))
  have z3_1081 : (k c w1081) = e := (Eq.trans (Eq.trans (sym c w1081) (Eq.symm (congr (Eq.trans (congr (sym w542 c) (Eq.refl d)) (sym w1080 d)) (Eq.refl c)))) (mid w542 d c (Eq.trans (sym w542 d) z4_542)))
  have z9_11 : (k w9 w11) = w78 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c b) (Eq.refl (k c d)))) (nest c b d)) (congr (Eq.trans (congr (sym c b) (Eq.refl d)) (sym w9 d)) (Eq.refl c))) (sym w18 c))
  have z3_50 : (k c w50) = w78 := (Eq.trans (Eq.trans (sym c w50) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym c b) (Eq.refl w11))) (rotate c b w11 z3_11)) (congr (sym w11 b) (Eq.refl c))))) z9_11)
  have z55_78 : (k w55 w78) = e := (Eq.trans (Eq.trans (sym w55 w78) (Eq.symm (congr z9_11 (Eq.refl w55)))) (both z9_55 z11_55))
  have z3_78 : (k c w78) = e := (Eq.trans (sym c w78) (rep_l c w18))
  have z10_78 : (k w10 w78) = w1015 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl (k c w18)))) (nest c a w18)) (congr (congr (sym c a) (Eq.refl w18)) (Eq.refl c))) (sym w155 c))
  have z3_1014 : (k c w1014) = w1015 := (Eq.trans (Eq.trans (sym c w1014) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl w78))) (rotate c a w78 z3_78)) (congr (sym w78 a) (Eq.refl c))))) z10_78)
  have z4_78 : (k d w78) = e := (Eq.trans (Eq.trans (sym d w78) (Eq.symm (congr (Eq.trans (congr (sym w9 d) (Eq.refl c)) (sym w18 c)) (Eq.refl d)))) (mid w9 c d (Eq.trans (sym w9 c) z3_9)))
  have z2_78 : (k b w78) = e := (Eq.trans (Eq.trans (sym b w78) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym c b) (Eq.refl d)) (sym w9 d)) (Eq.refl c)) (sym w18 c)) (Eq.refl b)))) (top_pair c b d))
  have z23_1014 : (k w23 w1014) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym d a) (Eq.refl b)) (sym w5 b)) (Eq.refl a)) (sym w8 a)) (sym w78 a))) (adjacent_c w78 d b a (Eq.trans (sym w78 d) z4_78) (Eq.trans (sym w78 b) z2_78)))
  have z1_1015 : (k a w1015) = e := (Eq.trans (Eq.trans (sym a w1015) (Eq.symm (congr (Eq.trans (congr (congr (sym c a) (Eq.refl w18)) (Eq.refl c)) (sym w155 c)) (Eq.refl a)))) (top_pair c a w18))
  have z23_1015 : (k w23 w1015) = w1060 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w1015 w22) (Eq.refl a))) (rotate w1015 w22 a (Eq.trans (sym w1015 a) z1_1015))) (congr z1_22 (Eq.refl w1015)))) (sym w1039 a))
  have z55_1014 : (k w55 w1014) = w1060 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w1014 c) z3_1014) (Eq.refl w23))) (rotate w1014 c w23 (Eq.trans (sym w1014 w23) z23_1014))) (congr (sym w23 c) (Eq.refl w1014)))) (Eq.trans (sym w1015 w23) z23_1015))
  have z59_78 : (k w59 w78) = w1060 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w78 a) (Eq.refl w55))) (rotate w78 a w55 (Eq.trans (sym w78 w55) z55_78))) (congr (sym w55 a) (Eq.refl w78)))) (Eq.trans (sym w1014 w55) z55_1014))
  have z78_216 : (k w78 w216) = w1095 := (Eq.trans (Eq.trans (sym w78 w216) (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w78 w59) z59_78) (Eq.refl d))) (rotate w78 w59 d (Eq.trans (sym w78 d) z4_78))))) (sym w1060 d))
  have z5_78 : (k w5 w78) = w1024 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w78 a) (Eq.refl d))) (rotate w78 a d (Eq.trans (sym w78 d) z4_78))) (congr (sym d a) (Eq.refl w78)))) (sym w1014 d))
  have z12_23 : (k w12 w23) = w67 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) z5_6)) (nest w5 c w6)) (congr (Eq.trans (congr (sym w5 c) (Eq.refl w6)) (sym w12 w6)) (Eq.refl w5))) (sym w24 w5))
  have z5_55 : (k w5 w55) = w67 := (Eq.trans (Eq.trans (sym w5 w55) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w23))) (rotate w5 c w23 z5_23)) (congr (sym w23 c) (Eq.refl w5))))) z12_23)
  have z3_67 : (k c w67) = e := (Eq.trans (Eq.trans (sym c w67) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w5 c) (Eq.refl w6)) (sym w12 w6)) (Eq.refl w5)) (sym w24 w5)) (Eq.refl c)))) (top_pair w5 c w6))
  have z5_11 : (k w5 w11) = w39 := (Eq.trans (Eq.trans (sym w5 w11) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl d))) (rotate w5 c d (Eq.trans (sym w5 d) z4_5))) (congr (sym d c) (Eq.refl w5))))) (sym w12 d))
  have z4_38 : (k d w38) = w39 := (Eq.trans (Eq.trans (sym d w38) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w11))) (rotate d a w11 z4_11)) (congr (sym w11 a) (Eq.refl d))))) z5_11)
  have z23_39 : (k w23 w39) = e := (Eq.trans (Eq.trans (sym w23 w39) (Eq.symm (congr (Eq.trans (congr (sym w11 a) (Eq.refl d)) (Eq.trans (sym w38 d) z4_38)) (Eq.refl w23)))) (path_middle d w23 w11 a z4_23 z4_11 (Eq.trans (sym w23 a) z1_23)))
  have z4_67 : (k d w67) = e := (Eq.trans (Eq.trans (sym d w67) (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w12) z12_23) (Eq.refl d))) (rotate w23 w12 d (Eq.trans (sym w23 d) z4_23)))) (Eq.trans (sym w39 w23) z23_39))
  have z67_78 : (k w67 w78) = e := (Eq.trans (Eq.trans (sym w67 w78) (Eq.symm (congr (Eq.trans (congr (sym w9 d) (Eq.refl c)) (sym w18 c)) (Eq.refl w67)))) (path_middle c w67 w9 d z3_67 z3_9 (Eq.trans (sym w67 d) z4_67)))
  have z55_1024 : (k w55 w1024) = e := (Eq.trans (Eq.trans (sym w55 w1024) (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w78 w5) z5_78) (Eq.refl w55))) (rotate w78 w5 w55 (Eq.trans (sym w78 w55) z55_78))) (congr (Eq.trans (sym w55 w5) z5_55) (Eq.refl w78)))) z67_78)
  have z61_78 : (k w61 w78) = e := (Eq.trans (sym w61 w78) (both z3_61 z18_61))
  have z1_204 : (k a w204) = e := (Eq.trans (sym a w204) (rep_l a w51))
  have z6_38 : (k w6 w38) = w204 := (Eq.trans (nest a b w11) (sym w51 a))
  have z5_204 : (k w5 w204) = w210 := (Eq.trans (Eq.trans (sym w5 w204) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z5_6 (Eq.refl w38))) (rotate w5 w6 w38 z5_38)) (congr (Eq.trans (sym w38 w6) z6_38) (Eq.refl w5))))) z23_38)
  have z1_209 : (k a w209) = w210 := (Eq.trans (Eq.trans (sym a w209) (Eq.symm (Eq.trans (rotate a d w204 z1_204) (congr (sym w204 d) (Eq.refl a))))) z5_204)
  have z11_204 : (k w11 w204) = e := (Eq.trans (Eq.trans (sym w11 w204) (Eq.symm (congr (sym w51 a) (Eq.refl w11)))) (mid w6 a w11 (Eq.trans (sym w6 a) z1_6)))
  have z2_204 : (k b w204) = e := (Eq.trans (Eq.trans (sym b w204) (Eq.symm (congr (sym w51 a) (Eq.refl b)))) (top_pair a b w11))
  have z78_204 : (k w78 w204) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w11 b) (Eq.refl c)) (Eq.trans (sym w50 c) z3_50)) (Eq.refl w204))) (path_left w11 w204 c b z11_204 (Eq.trans (sym w11 c) z3_11) (Eq.trans (sym w204 b) z2_204)))
  have z78_210 : (k w78 w210) = e := (Eq.trans (Eq.trans (sym w78 w210) (Eq.symm (congr (Eq.trans (congr (sym w204 d) (Eq.refl a)) (Eq.trans (sym w209 a) z1_209)) (Eq.refl w78)))) (path_left w204 w78 a d (Eq.trans (sym w204 w78) z78_204) (Eq.trans (sym w204 a) z1_204) (Eq.trans (sym w78 d) z4_78)))
  have z61_1014 : (k w61 w1014) = e := (Eq.trans (Eq.trans (sym w61 w1014) (Eq.trans (Eq.trans (Eq.symm (congr (sym w78 a) (Eq.refl w61))) (rotate w78 a w61 (Eq.trans (sym w78 w61) z61_78))) (congr (sym w61 a) (Eq.refl w78)))) (Eq.trans (sym w210 w78) z78_210))
  have h13800 : H w1095 := (lift_eq (Eq.trans (congr z55_1014 (Eq.refl d)) (sym w1060 d)) (hall w1014 d w55 (lift_eq (Eq.symm (Eq.trans (congr (sym w1014 d) (Eq.refl w55)) (Eq.trans (sym w1024 w55) z55_1024))) hz) (lift_eq (Eq.symm z61_1014) hz)))
  have h13794 : H w1100 := (lift_eq (Eq.trans (sym w218 w50) z50_218) (hall w216 w50 c (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w216 w50) z50_216) (Eq.refl c)) (Eq.trans (sym w1081 c) z3_1081))) hz) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w50 c) z3_50) (Eq.refl w216)) z78_216)) h13800)))
  have z3_218 : (k c w218) = e := (Eq.trans (sym c w218) (rep_l c w216))
  have z3_1082 : (k c w1082) = w1083 := (Eq.trans (Eq.trans (sym c w1082) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym c b) (Eq.refl w218))) (rotate c b w218 z3_218)) (congr (sym w218 b) (Eq.refl c))))) z9_218)
  have h5161 : H w1101 := (lift_eq (Eq.trans (congr z3_1082 (Eq.refl d)) (sym w1083 d)) (hall w1082 d c (lift_eq (Eq.symm (Eq.trans (congr (sym w1082 d) (Eq.refl c)) (Eq.trans (sym w1098 c) z3_1098))) hz) (lift_eq (Eq.symm (Eq.trans (congr (sym d c) (Eq.refl w1082)) z11_1082)) h13794)))
  have h13806 : H w1117 := (lift_eq (Eq.trans (congr (Eq.trans (sym w38 w18) z18_38) (Eq.refl w55)) (Eq.trans (sym w627 w55) z55_627)) (hall w18 w55 w38 (lift_eq (Eq.symm (Eq.trans (congr z18_55 (Eq.refl w38)) (Eq.trans (sym w615 w38) z38_615))) hz) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w55 w38) z38_55) (Eq.refl w18)) (Eq.trans (sym w218 w18) z18_218))) h5161)))
  have h27147 : H w1143 := (lift_eq (Eq.trans (congr z23_627 (Eq.refl c)) (sym w1116 c)) (hall w627 c w23 (lift_eq (Eq.symm (Eq.trans (congr (sym w627 c) (Eq.refl w23)) (sym w1109 w23))) h27149) (lift_eq (Eq.symm z55_627) h13806)))
  have z4_1116 : (k d w1116) = e := (Eq.trans (Eq.trans (sym d w1116) (Eq.symm (congr (sym w1113 a) (Eq.refl d)))) (top_pair a d w1110))
  have h9844 : H w1116 := cov w1116 (lift_eq (Eq.symm (Eq.trans (sym w1116 a) z1_1116)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1116 b) z2_1116)) hz) (lift_eq (Eq.symm (sym w1116 c)) h27147) (lift_eq (Eq.symm (Eq.trans (sym w1116 d) z4_1116)) hz)
  have z38_115 : (k w38 w115) = w964 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w115 a) (Eq.refl w11))) (rotate w115 a w11 (Eq.trans (sym w115 w11) z11_115))) (congr (sym w11 a) (Eq.refl w115)))) (Eq.trans (sym w643 w11) z11_643))
  have h2028 : H w964 := (lift_eq (Eq.trans (congr (Eq.trans (sym w23 w18) z18_23) (Eq.refl w38)) (Eq.trans (sym w115 w38) z38_115)) (hall w18 w38 w23 (lift_eq (Eq.symm (Eq.trans (congr z18_38 (Eq.refl w23)) (Eq.trans (sym w627 w23) z23_627))) h9844) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w38 w23) z23_38) (Eq.refl w18)) (Eq.trans (sym w210 w18) z18_210))) h2068)))
  have h796 : H w847 := cov w847 (lift_eq (Eq.symm (sym w847 a)) h1991) (lift_eq (Eq.symm (Eq.trans (sym w847 b) z2_847)) hz) (lift_eq (Eq.symm (Eq.trans (sym w847 c) z3_847)) hz) (lift_eq (Eq.symm (sym w847 d)) h2028)
  have h387 : H w643 := cov w643 (lift_eq (Eq.symm (Eq.trans (sym w643 a) z1_643)) hz) (lift_eq (Eq.symm (Eq.trans (sym w643 b) z2_643)) hz) (lift_eq (Eq.symm (sym w643 c)) h796) (lift_eq (Eq.symm (Eq.trans (sym w643 d) z4_643)) hz)
  have z1_927 : (k a w927) = e := (Eq.trans (sym a w927) (rep_l a w198))
  have z2_929 : (k b w929) = e := (Eq.trans (sym b w929) (rep_l b w927))
  have z3_929 : (k c w929) = e := (Eq.trans (Eq.trans (sym c w929) (Eq.symm (congr (Eq.trans (congr (sym w115 c) (Eq.refl w6)) (Eq.trans (sym w198 w6) z6_198)) (Eq.refl c)))) (mid w115 w6 c (Eq.trans (sym w115 w6) z6_115)))
  have z6_69 : (k w6 w69) = e := (Eq.trans (Eq.symm (congr (sym b a) (Eq.trans (sym w23 w9) z9_23))) (path b w23 w9 a z2_23 z2_9 (Eq.trans (sym w23 a) z1_23)))
  have z21_69 : (k w21 w69) = e := (both z3_69 z6_69)
  have z4_929 : (k d w929) = e := (Eq.trans (Eq.trans (sym d w929) (Eq.symm (congr (Eq.trans (congr (sym w69 d) (Eq.refl w21)) (Eq.trans (sym w115 w21) z21_115)) (Eq.refl d)))) (mid w69 w21 d (Eq.trans (sym w69 w21) z21_69)))
  have h2035 : H w929 := cov w929 (lift_eq (Eq.symm (Eq.trans (sym w929 a) z1_929)) hz) (lift_eq (Eq.symm (Eq.trans (sym w929 b) z2_929)) hz) (lift_eq (Eq.symm (Eq.trans (sym w929 c) z3_929)) hz) (lift_eq (Eq.symm (Eq.trans (sym w929 d) z4_929)) hz)
  have z11_190 : (k w11 w190) = e := (Eq.trans (Eq.symm (congr (sym d c) (sym w101 c))) (fork d w101 c z4_101))
  have z3_146 : (k c w146) = e := (Eq.trans (sym c w146) (rep_l c w14))
  have z69_146 : (k w69 w146) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl w146))) (path_left w23 w146 b c z23_146 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w146 c) z3_146)))
  have z11_69 : (k w11 w69) = w198 := (Eq.trans (Eq.trans (rotate c d w69 z3_69) (congr (sym w69 d) (Eq.refl c))) (sym w115 c))
  have z10_198 : (k w10 w198) = w1144 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl (k c w115)))) (nest c a w115)) (congr (congr (sym c a) (Eq.refl w115)) (Eq.refl c))) (sym w848 c))
  have h2039 : H w1144 := (lift_eq (Eq.trans (congr z11_69 (Eq.refl w10)) (Eq.trans (sym w198 w10) z10_198)) (hall w69 w10 w11 (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w69 w10) z10_69) (Eq.refl w11)) (Eq.trans (sym w190 w11) z11_190))) hz) (lift_eq (Eq.symm (Eq.trans (congr z10_11 (Eq.refl w69)) (Eq.trans (sym w146 w69) z69_146))) hz)))
  have z3_198 : (k c w198) = e := (Eq.trans (sym c w198) (rep_l c w115))
  have z3_927 : (k c w927) = w1144 := (Eq.trans (Eq.trans (sym c w927) (Eq.trans (Eq.trans (Eq.symm (congr (sym w198 a) (Eq.refl c))) (rotate w198 a c (Eq.trans (sym w198 c) z3_198))) (congr (sym c a) (Eq.refl w198)))) z10_198)
  have z19_23 : (k w19 w23) = w117 := (Eq.trans (Eq.trans (rotate w5 w9 w23 z5_23) (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl w5))) (sym w69 w5))
  have z5_18 : (k w5 w18) = w107 := (Eq.trans (Eq.trans (sym w5 w18) (Eq.symm (rotate w5 w9 d (Eq.trans (sym w5 d) z4_5)))) (sym w19 d))
  have z4_106 : (k d w106) = w107 := (Eq.trans (Eq.trans (sym d w106) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w18))) (rotate d a w18 z4_18)) (congr (sym w18 a) (Eq.refl d))))) z5_18)
  have z23_107 : (k w23 w107) = e := (Eq.trans (Eq.trans (sym w23 w107) (Eq.symm (congr (Eq.trans (congr (sym w18 a) (Eq.refl d)) (Eq.trans (sym w106 d) z4_106)) (Eq.refl w23)))) (path_middle d w23 w18 a z4_23 z4_18 (Eq.trans (sym w23 a) z1_23)))
  have z4_117 : (k d w117) = e := (Eq.trans (Eq.trans (sym d w117) (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w19) z19_23) (Eq.refl d))) (rotate w23 w19 d (Eq.trans (sym w23 d) z4_23)))) (Eq.trans (sym w107 w23) z23_107))
  have z11_117 : (k w11 w117) = w1165 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w117 c) (Eq.refl d))) (rotate w117 c d (Eq.trans (sym w117 d) z4_117))) (congr (sym d c) (Eq.refl w117)))) (sym w128 d))
  have z8_23 : (k w8 w23) = e := (Eq.trans (Eq.trans (sym w8 w23) (Eq.symm (congr (sym w8 a) (Eq.refl w8)))) (rep_l w8 a))
  have z8_34 : (k w8 w34) = e := (Eq.trans (Eq.trans (sym w8 w34) (Eq.symm (congr (sym w8 c) (Eq.refl w8)))) (rep_l w8 c))
  have z23_34 : (k w23 w34) = w393 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w8 a) (Eq.refl w34))) (rotate w8 a w34 z8_34)) (congr (sym w34 a) (Eq.refl w8))) (sym w41 w8))
  have z8_55 : (k w8 w55) = w393 := (Eq.trans (Eq.trans (sym w8 w55) (Eq.trans (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl w8))) (rotate w23 c w8 (Eq.trans (sym w23 w8) z8_23))) (congr (sym w8 c) (Eq.refl w23)))) (Eq.trans (sym w34 w23) z23_34))
  have z1_393 : (k a w393) = e := (Eq.trans (Eq.trans (sym a w393) (Eq.symm (congr (Eq.trans (congr (sym w34 a) (Eq.refl w8)) (sym w41 w8)) (Eq.refl a)))) (mid w34 w8 a (Eq.trans (sym w34 w8) z8_34)))
  have z2_34 : (k b w34) = w35 := (Eq.trans (Eq.trans (sym b w34) (Eq.symm (Eq.trans (nest b w5 c) (congr (sym w8 c) (Eq.refl b))))) z8_9)
  have z23_35 : (k w23 w35) = e := (Eq.trans (Eq.trans (sym w23 w35) (Eq.symm (congr (Eq.trans (congr (sym w9 w5) (Eq.refl b)) (sym w19 b)) (Eq.refl w23)))) (path_middle b w23 w9 w5 z2_23 z2_9 (Eq.trans (sym w23 w5) z5_23)))
  have z2_393 : (k b w393) = e := (Eq.trans (Eq.trans (sym b w393) (Eq.trans (Eq.trans (Eq.symm (congr z23_34 (Eq.refl b))) (rotate w23 w34 b (Eq.trans (sym w23 b) z2_23))) (congr z2_34 (Eq.refl w23)))) (Eq.trans (sym w35 w23) z23_35))
  have z3_393 : (k c w393) = e := (Eq.trans (Eq.trans (sym c w393) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w8 c) (Eq.refl a)) (sym w34 a)) (Eq.refl w8)) (sym w41 w8)) (Eq.refl c)))) (top_pair w8 c a))
  have z5_61 : (k w5 w61) = e := (Eq.trans (Eq.symm (congr (sym d a) (Eq.trans (sym w23 w11) z11_23))) (path d w23 w11 a z4_23 z4_11 (Eq.trans (sym w23 a) z1_23)))
  have z4_197 : (k d w197) = e := (Eq.trans (Eq.trans (sym d w197) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl b)) (sym w61 b)) (Eq.refl d)))) (path_left w23 d b w11 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 b) z2_23) z4_11))
  have z2_50 : (k b w50) = e := (Eq.trans (sym b w50) (rep_l b w11))
  have z6_191 : (k w6 w191) = e := (Eq.trans (Eq.symm (congr (sym b a) (sym w50 a))) (fork b w50 a z2_50))
  have z22_191 : (k w22 w191) = w247 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 d) (Eq.refl w191))) (rotate w6 d w191 z6_191)) (congr (sym w191 d) (Eq.refl w6))) (sym w243 w6))
  have z1_191 : (k a w191) = e := (Eq.trans (sym a w191) (rep_l a w50))
  have z23_50 : (k w23 w50) = w197 := (Eq.trans (Eq.trans (sym w23 w50) (Eq.trans (rotate b w11 w23 z2_23) (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl b)))) (sym w61 b))
  have z23_191 : (k w23 w191) = w250 := (Eq.trans (Eq.trans (nest a w8 w50) (congr z23_50 (Eq.refl a))) (sym w197 a))
  have z1_247 : (k a w247) = w250 := (Eq.trans (Eq.trans (sym a w247) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z1_22 (Eq.refl w191))) (rotate a w22 w191 z1_191)) (congr (Eq.trans (sym w191 w22) z22_191) (Eq.refl a))))) z23_191)
  have z4_250 : (k d w250) = e := (Eq.trans (Eq.trans (sym d w250) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w191 d) (Eq.refl w6)) (sym w243 w6)) (Eq.refl a)) (Eq.trans (sym w247 a) z1_247)) (Eq.refl d)))) (star w191 w6 a d (Eq.trans (sym w191 w6) z6_191) (Eq.trans (sym w191 a) z1_191) (Eq.trans (sym w6 a) z1_6)).1)
  have z5_197 : (k w5 w197) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w197))) (rotate d a w197 z4_197)) (congr (sym w197 a) (Eq.refl d))) (Eq.trans (sym w250 d) z4_250))
  have z8_61 : (k w8 w61) = e := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w61 b) (Eq.refl w5))) (rotate w61 b w5 (Eq.trans (sym w61 w5) z5_61))) (congr (sym w5 b) (Eq.refl w61)))) (Eq.trans (sym w197 w5) z5_197))
  have z23_37 : (k w23 w37) = e := (Eq.trans (sym w23 w37) (both z4_23 z8_23))
  have z37_55 : (k w37 w55) = w1161 := (Eq.trans (Eq.trans (sym w37 w55) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w37 c) (Eq.refl w23))) (rotate w37 c w23 (Eq.trans (sym w37 w23) z23_37))) (congr (sym w23 c) (Eq.refl w37))))) (sym w647 w23))
  have z1_37 : (k a w37) = e := (Eq.trans (Eq.trans (sym a w37) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym d a) (Eq.refl b)) (sym w5 b)) (Eq.refl d)) (sym w8 d)) (Eq.refl a)))) (top_pair d a b))
  have z10_37 : (k w10 w37) = w649 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w37 c) (Eq.refl a))) (rotate w37 c a (Eq.trans (sym w37 a) z1_37)))) (sym w647 a))
  have z4_37 : (k d w37) = e := (Eq.trans (sym d w37) (rep_l d w8))
  have z5_649 : (k w5 w649) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a d)) (Eq.trans (sym w37 w10) z10_37))) (path a w37 w10 d z1_37 z1_10 (Eq.trans (sym w37 d) z4_37)))
  have z2_37 : (k b w37) = e := (Eq.trans (Eq.trans (sym b w37) (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl d)) (sym w8 d)) (Eq.refl b)))) (mid w5 d b (Eq.trans (sym w5 d) z4_5)))
  have z28_37 : (k w28 w37) = w2314 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w37 w10) z10_37) (Eq.refl b))) (rotate w37 w10 b (Eq.trans (sym w37 b) z2_37)))) (sym w649 b))
  have z37_129 : (k w37 w129) = w2315 := (Eq.trans (Eq.trans (rotate d w8 w129 z4_129) (congr (sym w129 w8) (Eq.refl d))) (sym w450 d))
  have z4_2314 : (k d w2314) = w2315 := (Eq.trans (Eq.trans (sym d w2314) (Eq.trans (Eq.symm (congr (Eq.trans (sym w37 w28) z28_37) (Eq.refl d))) (rotate w37 w28 d (Eq.trans (sym w37 d) z4_37)))) (Eq.trans (sym w129 w37) z37_129))
  have z1_2314 : (k a w2314) = e := (Eq.trans (Eq.trans (sym a w2314) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w37 w10) z10_37) (Eq.refl b)) (sym w649 b)) (Eq.refl a)))) (path_left w37 a b w10 (Eq.trans (sym w37 a) z1_37) (Eq.trans (sym w37 b) z2_37) z1_10))
  have z4_7 : (k d w7) = e := (Eq.trans (Eq.trans (sym d w7) (Eq.symm (congr (sym d b) (Eq.refl d)))) (rep_l d b))
  have z5_7 : (k w5 w7) = w37 := (Eq.trans (Eq.trans (sym w5 w7) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl d))) (rotate w5 b d (Eq.trans (sym w5 d) z4_5))) (congr (sym d b) (Eq.refl w5))))) (sym w8 d))
  have z4_36 : (k d w36) = w37 := (Eq.trans (Eq.trans (sym d w36) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w7))) (rotate d a w7 z4_7)) (congr (sym w7 a) (Eq.refl d))))) z5_7)
  have z7_129 : (k w7 w129) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b d)) (sym w28 d))) (fork b w28 d z2_28))
  have z36_129 : (k w36 w129) = w1598 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w129 a) (Eq.refl w7))) (rotate w129 a w7 (Eq.trans (sym w129 w7) z7_129))) (congr (sym w7 a) (Eq.refl w129)))) (sym w183 w7))
  have z4_1598 : (k d w1598) = w2315 := (Eq.trans (Eq.trans (sym d w1598) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z4_36 (Eq.refl w129))) (rotate d w36 w129 z4_129)) (congr (Eq.trans (sym w129 w36) z36_129) (Eq.refl d))))) z37_129)
  have z1_2315 : (k a w2315) = e := (Eq.trans (Eq.trans (sym a w2315) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w129 a) (Eq.refl w7)) (sym w183 w7)) (Eq.refl d)) (Eq.trans (sym w1598 d) z4_1598)) (Eq.refl a)))) (star w129 w7 d a (Eq.trans (sym w129 w7) z7_129) (Eq.trans (sym w129 d) z4_129) (Eq.trans (sym w7 d) z4_7)).1)
  have z5_2314 : (k w5 w2314) = e := (Eq.trans (Eq.trans (rotate a d w2314 z1_2314) (congr (Eq.trans (sym w2314 d) z4_2314) (Eq.refl a))) (Eq.trans (sym w2315 a) z1_2315))
  have z8_649 : (k w8 w649) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl w649))) (rotate w5 b w649 z5_649)) (congr (sym w649 b) (Eq.refl w5))) (Eq.trans (sym w2314 w5) z5_2314))
  have z37_56 : (k w37 w56) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w8 d) (Eq.refl (k w8 w10)))) (nest w8 d w10)) (congr (Eq.trans (congr (sym w8 d) (Eq.refl w10)) (Eq.trans (sym w37 w10) z10_37)) (Eq.refl w8))) (Eq.trans (sym w649 w8) z8_649))
  have z37_59 : (k w37 w59) = e := (Eq.trans (Eq.trans (sym w37 w59) (Eq.symm (congr z1_56 (Eq.refl w37)))) (both z1_37 (Eq.trans (sym w56 w37) z37_56)))
  have z1_1161 : (k a w1161) = e := (Eq.trans (Eq.trans (sym a w1161) (Eq.trans (Eq.symm (congr z37_55 (Eq.refl a))) (rotate w37 w55 a (Eq.trans (sym w37 a) z1_37)))) (Eq.trans (sym w59 w37) z37_59))
  have z9_37 : (k w9 w37) = w955 := (Eq.trans (Eq.trans (rotate b c w37 z2_37) (congr (sym w37 c) (Eq.refl b))) (sym w647 b))
  have z5_37 : (k w5 w37) = e := (Eq.trans (sym w5 w37) (both z4_5 (Eq.trans (sym w8 w5) z5_8)))
  have z19_37 : (k w19 w37) = w2324 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (Eq.refl (k w5 w9)) z5_7)) (nest w5 w9 w7)) (congr (sym w19 w7) (Eq.refl w5))) (sym w108 w5))
  have z5_955 : (k w5 w955) = w2324 := (Eq.trans (Eq.trans (sym w5 w955) (Eq.trans (Eq.symm (congr (Eq.trans (sym w37 w9) z9_37) (Eq.refl w5))) (rotate w37 w9 w5 (Eq.trans (sym w37 w5) z5_37)))) z19_37)
  have z6_955 : (k w6 w955) = e := (Eq.trans (Eq.symm (congr (sym b a) (Eq.trans (sym w37 w9) z9_37))) (path b w37 w9 a z2_37 z2_9 (Eq.trans (sym w37 a) z1_37)))
  have z4_31 : (k d w31) = e := (Eq.trans (Eq.trans (sym d w31) (Eq.symm (congr (sym w19 a) (Eq.refl d)))) (top_pair a d w9))
  have z1_31 : (k a w31) = e := (Eq.trans (sym a w31) (rep_l a w19))
  have z31_37 : (k w31 w37) = e := (Eq.trans (Eq.trans (sym w31 w37) (Eq.symm (congr (Eq.trans (congr (sym w7 a) (Eq.refl d)) (Eq.trans (sym w36 d) z4_36)) (Eq.refl w31)))) (path_middle d w31 w7 a z4_31 z4_7 (Eq.trans (sym w31 a) z1_31)))
  have z1_2324 : (k a w2324) = e := (Eq.trans (Eq.trans (sym a w2324) (Eq.trans (Eq.symm (congr (Eq.trans (sym w37 w19) z19_37) (Eq.refl a))) (rotate w37 w19 a (Eq.trans (sym w37 a) z1_37)))) z31_37)
  have z2_2324 : (k b w2324) = e := (Eq.trans (Eq.trans (sym b w2324) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.refl (k w5 w9)) (sym d b)) (sym w19 w7)) (Eq.refl w5)) (sym w108 w5)) (Eq.refl b)))) (matching_b w5 d w9 b (Eq.trans (sym w5 d) z4_5) (Eq.trans (sym w9 b) z2_9)))
  have z6_2324 : (k w6 w2324) = e := (both z1_2324 z2_2324)
  have z23_955 : (k w23 w955) = e := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w6 w5) z5_6) (Eq.refl w955))) (rotate w6 w5 w955 z6_955)) (congr (Eq.trans (sym w955 w5) z5_955) (Eq.refl w6))) (Eq.trans (sym w2324 w6) z6_2324))
  have z2_1161 : (k b w1161) = e := (Eq.trans (Eq.trans (sym b w1161) (rotate w23 w647 b (Eq.trans (sym w23 b) z2_23))) (Eq.trans (sym w955 w23) z23_955))
  have z3_1161 : (k c w1161) = e := (Eq.trans (Eq.trans (sym c w1161) (Eq.symm (congr (Eq.trans (congr (sym w37 c) (Eq.refl w23)) (sym w647 w23)) (Eq.refl c)))) (mid w37 w23 c (Eq.trans (sym w37 w23) z23_37)))
  have z4_61 : (k d w61) = e := (Eq.trans (sym d w61) (rep_l d w55))
  have z37_61 : (k w37 w61) = e := (both z4_61 z8_61)
  have z4_1161 : (k d w1161) = e := (Eq.trans (Eq.trans (sym d w1161) (Eq.trans (Eq.symm (congr z37_55 (Eq.refl d))) (rotate w37 w55 d (Eq.trans (sym w37 d) z4_37)))) (Eq.trans (sym w61 w37) z37_61))
  have h19951 : H w1161 := cov w1161 (lift_eq (Eq.symm (Eq.trans (sym w1161 a) z1_1161)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1161 b) z2_1161)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1161 c) z3_1161)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1161 d) z4_1161)) hz)
  have h2835 : H w1164 := (lift_eq (Eq.trans (congr z8_55 (Eq.refl d)) (sym w393 d)) (hall w55 d w8 (lift_eq (Eq.symm (Eq.trans (congr (sym w55 d) (Eq.refl w8)) (Eq.trans (sym w61 w8) z8_61))) hz) (lift_eq (Eq.symm z37_55) h19951)))
  have h2128 : H w393 := cov w393 (lift_eq (Eq.symm (Eq.trans (sym w393 a) z1_393)) hz) (lift_eq (Eq.symm (Eq.trans (sym w393 b) z2_393)) hz) (lift_eq (Eq.symm (Eq.trans (sym w393 c) z3_393)) hz) (lift_eq (Eq.symm (sym w393 d)) h2835)
  have z1_207 : (k a w207) = w210 := (Eq.trans (Eq.trans (sym a w207) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z1_22 (Eq.refl w38))) (rotate a w22 w38 z1_38)) (congr (sym w38 w22) (Eq.refl a))))) z23_38)
  have z5_22 : (k w5 w22) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a d)) (sym w6 d))) (fork a w6 d z1_6))
  have z12_22 : (k w12 w22) = w53 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w22))) (rotate w5 c w22 z5_22)) (congr (sym w22 c) (Eq.refl w5))) (sym w48 w5))
  have z1_49 : (k a w49) = e := (Eq.trans (sym a w49) (rep_l a w48))
  have z5_49 : (k w5 w49) = w747 := (Eq.trans (nest a d w48) (sym w53 a))
  have z1_722 : (k a w722) = w747 := (Eq.trans (Eq.trans (sym a w722) (Eq.trans (Eq.symm (congr (sym w49 d) (Eq.refl a))) (rotate w49 d a (Eq.trans (sym w49 a) z1_49)))) z5_49)
  have h192 : H w747 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 d) (Eq.refl c)) (sym w22 c)) (Eq.refl a)) (sym w48 a)) (Eq.refl d)) (sym w49 d)) (Eq.refl a)) (Eq.trans (sym w722 a) z1_722)) (b₂_base a b d c (b₂ a b d c (fun w l1 l2 l3 l4 => cov w l1 l2 l4 l3))))
  have h182 : H w210 := (lift_eq (Eq.symm (Eq.trans (Eq.trans (Eq.symm (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym d c) (Eq.refl a)) (sym w11 a)) (Eq.refl w22)) (sym w38 w22)) (Eq.refl a)) (Eq.trans (sym w207 a) z1_207))) (class_two d a w22 c z4_22 (Eq.trans (congr (sym d a) (Eq.refl w22)) z5_22) (Eq.trans (congr z1_22 (Eq.refl d)) (Eq.trans (sym w23 d) z4_23))).2.2) (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym d a) (Eq.refl c)) (sym w5 c)) (Eq.refl w22)) z12_22) (Eq.refl a)) (sym w53 a)))) h192)
  have h471 : H w67 := (lift_eq z5_55 (hall d w55 a (lift_eq (Eq.symm (sym w61 a)) h182) (lift_eq (Eq.symm (Eq.trans (congr (sym w55 a) (Eq.refl d)) (sym w59 d))) h167)))
  have h1881 : H w70 := (lift_eq (sym w67 b) (child w67 b h471))
  have h1880 : H w117 := (lift_eq (Eq.trans (congr (sym w55 b) (Eq.refl w5)) (sym w69 w5)) (hall b w5 w55 (lift_eq (Eq.symm z8_55) h2128) (lift_eq (Eq.symm (Eq.trans (congr z5_55 (Eq.refl b)) (sym w67 b))) h1881)))
  have h9853 : H w1165 := (lift_eq (Eq.trans (sym w117 w11) z11_117) (child w117 w11 h1880))
  have z3_39 : (k c w39) = e := (Eq.trans (Eq.trans (sym c w39) (Eq.symm (congr (Eq.trans (congr (sym w5 c) (Eq.refl d)) (sym w12 d)) (Eq.refl c)))) (mid w5 d c (Eq.trans (sym w5 d) z4_5)))
  have z39_69 : (k w39 w69) = e := (Eq.trans (Eq.trans (sym w39 w69) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl w39)))) (path_left w23 w39 b c z23_39 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w39 c) z3_39)))
  have h2040 : H w965 := (lift_eq (Eq.trans (congr z11_69 (Eq.refl w5)) (Eq.trans (sym w198 w5) z5_198)) (hall w69 w5 w11 (lift_eq (Eq.symm (Eq.trans (congr (sym w69 w5) (Eq.refl w11)) (Eq.trans (sym w117 w11) z11_117))) h9853) (lift_eq (Eq.symm (Eq.trans (congr z5_11 (Eq.refl w69)) z39_69)) hz)))
  have h797 : H w927 := cov w927 (lift_eq (Eq.symm (Eq.trans (sym w927 a) z1_927)) hz) (lift_eq (Eq.symm (sym w927 b)) h2035) (lift_eq (Eq.symm (Eq.trans (sym w927 c) z3_927)) h2039) (lift_eq (Eq.symm (sym w927 d)) h2040)
  have h388 : H w198 := cov w198 (lift_eq (Eq.symm (sym w198 a)) h797) (lift_eq (Eq.symm (Eq.trans (sym w198 b) z2_198)) hz) (lift_eq (Eq.symm (Eq.trans (sym w198 c) z3_198)) hz) (lift_eq (Eq.symm (Eq.trans (sym w198 d) z4_198)) hz)
  have z4_115 : (k d w115) = e := (Eq.trans (sym d w115) (rep_l d w69))
  have h177 : H w115 := cov w115 (lift_eq (Eq.symm (sym w115 a)) h387) (lift_eq (Eq.symm (Eq.trans (sym w115 b) z2_115)) hz) (lift_eq (Eq.symm (sym w115 c)) h388) (lift_eq (Eq.symm (Eq.trans (sym w115 d) z4_115)) hz)
  have h68 : H w69 := cov w69 (lift_eq (Eq.symm (sym w69 a)) h173) (lift_eq (Eq.symm (Eq.trans (sym w69 b) z2_69)) hz) (lift_eq (Eq.symm (Eq.trans (sym w69 c) z3_69)) hz) (lift_eq (Eq.symm (sym w69 d)) h177)
  have z3_55 : (k c w55) = e := (Eq.trans (sym c w55) (rep_l c w23))
  have z1_250 : (k a w250) = e := (Eq.trans (sym a w250) (rep_l a w197))
  have z2_250 : (k b w250) = e := (Eq.trans (Eq.trans (sym b w250) (Eq.symm (congr (Eq.trans (congr z23_50 (Eq.refl a)) (sym w197 a)) (Eq.refl b)))) (path_left w23 b a w50 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w23 a) z1_23) z2_50))
  have z1_1181 : (k a w1181) = e := (Eq.trans (sym a w1181) (rep_l a w1172))
  have z9_250 : (k w9 w250) = w1196 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w250 c) (Eq.refl b))) (rotate w250 c b (Eq.trans (sym w250 b) z2_250)))) (sym w1172 b))
  have z9_197 : (k w9 w197) = e := (Eq.trans (Eq.symm (congr (sym c b) (sym w61 b))) (fork c w61 b z3_61))
  have z1_1196 : (k a w1196) = e := (Eq.trans (Eq.trans (sym a w1196) (Eq.symm (congr (Eq.trans (congr (sym w197 a) (Eq.refl w9)) (Eq.trans (sym w250 w9) z9_250)) (Eq.refl a)))) (mid w197 w9 a (Eq.trans (sym w197 w9) z9_197)))
  have z6_197 : (k w6 w197) = e := (Eq.trans (Eq.symm (congr (sym b a) z23_50)) (path b w23 w50 a z2_23 z2_50 (Eq.trans (sym w23 a) z1_23)))
  have z2_615 : (k b w615) = e := (Eq.trans (Eq.trans (sym b w615) (Eq.symm (congr (Eq.trans (congr (sym w61 b) (Eq.refl c)) (sym w197 c)) (Eq.refl b)))) (mid w61 c b (Eq.trans (sym w61 c) z3_61)))
  have z6_615 : (k w6 w615) = w1198 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym b a) (Eq.refl w615))) (rotate b a w615 z2_615)) (congr (sym w615 a) (Eq.refl b))) (sym w1197 b))
  have z21_197 : (k w21 w197) = w1198 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 c) (Eq.refl w197))) (rotate w6 c w197 z6_197)) (congr (sym w197 c) (Eq.refl w6))) (Eq.trans (sym w615 w6) z6_615))
  have z1_1198 : (k a w1198) = e := (Eq.trans (Eq.trans (sym a w1198) (Eq.symm (congr (Eq.trans (congr (sym w615 a) (Eq.refl b)) (sym w1197 b)) (Eq.refl a)))) (mid w615 b a (Eq.trans (sym w615 b) z2_615)))
  have z57_61 : (k w57 w61) = e := (Eq.trans (Eq.trans (sym w57 w61) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl d)) (sym w55 d)) (Eq.refl w57)))) (path_left w23 w57 d c z23_57 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w57 c) z3_57)))
  have z57_197 : (k w57 w197) = e := (Eq.trans (sym w57 w197) (both z2_57 (Eq.trans (sym w61 w57) z57_61)))
  have z6_250 : (k w6 w250) = e := (Eq.trans (sym w6 w250) (both z1_6 (Eq.trans (sym w197 w6) z6_197)))
  have z21_250 : (k w21 w250) = w1229 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w250 c) (Eq.refl w6))) (rotate w250 c w6 (Eq.trans (sym w250 w6) z6_250))) (congr (sym w6 c) (Eq.refl w250)))) (sym w1172 w6))
  have h14406 : H w1229 := (lift_eq (Eq.trans (sym w250 w21) z21_250) (hall w197 w21 a (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w197 w21) z21_197) (Eq.refl a)) (Eq.trans (sym w1198 a) z1_1198))) hz) (lift_eq (Eq.symm (Eq.trans (congr (sym w21 a) (Eq.refl w197)) z57_197)) hz)))
  have h5492 : H w1249 := (lift_eq (sym w1181 b) (hall w1172 b a (lift_eq (Eq.symm (Eq.trans (congr (sym w1172 b) (Eq.refl a)) (Eq.trans (sym w1196 a) z1_1196))) hz) (lift_eq (Eq.symm (congr (sym b a) (Eq.refl w1172))) h14406)))
  have z3_1181 : (k c w1181) = e := (Eq.trans (Eq.trans (sym c w1181) (Eq.symm (congr (Eq.trans (congr (sym w250 c) (Eq.refl a)) (sym w1172 a)) (Eq.refl c)))) (mid w250 a c (Eq.trans (sym w250 a) z1_250)))
  have z4_615 : (k d w615) = e := (Eq.trans (Eq.trans (sym d w615) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w23 c) (Eq.refl d)) (sym w55 d)) (Eq.refl b)) (sym w61 b)) (Eq.refl c)) (sym w197 c)) (Eq.refl d)))) (adjacent_a w23 d b c (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 b) z2_23)))
  have z5_615 : (k w5 w615) = w1309 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w615))) (rotate d a w615 z4_615)) (congr (sym w615 a) (Eq.refl d))) (sym w1197 d))
  have z12_197 : (k w12 w197) = w1309 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w197))) (rotate w5 c w197 z5_197)) (congr (sym w197 c) (Eq.refl w5))) (Eq.trans (sym w615 w5) z5_615))
  have z1_1309 : (k a w1309) = e := (Eq.trans (Eq.trans (sym a w1309) (Eq.symm (congr (Eq.trans (congr (sym w615 a) (Eq.refl d)) (sym w1197 d)) (Eq.refl a)))) (mid w615 d a (Eq.trans (sym w615 d) z4_615)))
  have z11_15 : (k w11 w15) = e := (both z3_15 z4_15)
  have z15_197 : (k w15 w197) = e := (Eq.trans (Eq.trans (sym w15 w197) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl b)) (sym w61 b)) (Eq.refl w15)))) (path_left w23 w15 b w11 (Eq.trans (sym w23 w15) z15_23) (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w15 w11) z11_15)))
  have z5_250 : (k w5 w250) = e := (Eq.trans (sym w5 w250) (both z1_5 (Eq.trans (sym w197 w5) z5_197)))
  have z11_197 : (k w11 w197) = e := (Eq.trans (Eq.trans (sym w11 w197) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl b)) (sym w61 b)) (Eq.refl w11)))) (mid w23 b w11 (Eq.trans (sym w23 b) z2_23)))
  have z11_250 : (k w11 w250) = e := (Eq.trans (Eq.trans (sym w11 w250) (Eq.trans (Eq.trans (Eq.symm (congr (sym w197 a) (Eq.refl w11))) (rotate w197 a w11 (Eq.trans (sym w197 w11) z11_197))) (congr (sym w11 a) (Eq.refl w197)))) z38_197)
  have z4_1172 : (k d w1172) = e := (Eq.trans (Eq.trans (sym d w1172) (Eq.trans (Eq.trans (Eq.symm (congr (sym w250 c) (Eq.refl d))) (rotate w250 c d (Eq.trans (sym w250 d) z4_250))) (congr (sym d c) (Eq.refl w250)))) z11_250)
  have z5_1172 : (k w5 w1172) = w1326 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w1172 a) (Eq.refl d))) (rotate w1172 a d (Eq.trans (sym w1172 d) z4_1172))) (congr (sym d a) (Eq.refl w1172)))) (sym w1181 d))
  have z12_250 : (k w12 w250) = w1326 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w250 c) (Eq.refl w5))) (rotate w250 c w5 (Eq.trans (sym w250 w5) z5_250))) (congr (sym w5 c) (Eq.refl w250)))) (Eq.trans (sym w1172 w5) z5_1172))
  have h5519 : H w1326 := (lift_eq (Eq.trans (sym w250 w12) z12_250) (hall w197 w12 a (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w197 w12) z12_197) (Eq.refl a)) (Eq.trans (sym w1309 a) z1_1309))) hz) (lift_eq (Eq.symm (Eq.trans (congr (sym w12 a) (Eq.refl w197)) z15_197)) hz)))
  have h2076 : H w1181 := cov w1181 (lift_eq (Eq.symm (Eq.trans (sym w1181 a) z1_1181)) hz) (lift_eq (Eq.symm (sym w1181 b)) h5492) (lift_eq (Eq.symm (Eq.trans (sym w1181 c) z3_1181)) hz) (lift_eq (Eq.symm (sym w1181 d)) h5519)
  have z9_50 : (k w9 w50) = e := (Eq.trans (Eq.symm (congr (sym c b) (sym w11 b))) (fork c w11 b z3_11))
  have z17_50 : (k w17 w50) = w234 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w9 a) (Eq.refl w50))) (rotate w9 a w50 z9_50)) (congr (sym w50 a) (Eq.refl w9))) (sym w191 w9))
  have z1_234 : (k a w234) = e := (Eq.trans (Eq.trans (sym a w234) (Eq.symm (congr (Eq.trans (congr (sym w50 a) (Eq.refl w9)) (sym w191 w9)) (Eq.refl a)))) (mid w50 w9 a (Eq.trans (sym w50 w9) z9_50)))
  have z23_234 : (k w23 w234) = w1380 := (Eq.trans (Eq.trans (rotate a w8 w234 z1_234) (congr (sym w234 w8) (Eq.refl a))) (sym w1376 a))
  have z1_1380 : (k a w1380) = e := (Eq.trans (sym a w1380) (rep_l a w1376))
  have z6_234 : (k w6 w234) = e := (Eq.trans (Eq.trans (sym w6 w234) (Eq.symm (congr (Eq.trans (congr (sym w50 a) (Eq.refl w9)) (sym w191 w9)) (sym b a)))) (star w50 w9 b a (Eq.trans (sym w50 w9) z9_50) (Eq.trans (sym w50 b) z2_50) (Eq.trans (sym w9 b) z2_9)).2)
  have z22_234 : (k w22 w234) = w1378 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 d) (Eq.refl w234))) (rotate w6 d w234 z6_234)) (congr (sym w234 d) (Eq.refl w6))) (sym w1374 w6))
  have z1_1378 : (k a w1378) = w1380 := (Eq.trans (Eq.trans (sym a w1378) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z1_22 (Eq.refl w234))) (rotate a w22 w234 z1_234)) (congr (Eq.trans (sym w234 w22) z22_234) (Eq.refl a))))) z23_234)
  have z2_1380 : (k b w1380) = e := (Eq.trans (Eq.trans (sym b w1380) (Eq.symm (congr (Eq.trans (sym w1378 a) z1_1378) (Eq.refl b)))) (top_pair a b w1374))
  have z3_233 : (k c w233) = e := (Eq.trans (sym c w233) (rep_l c w191))
  have z9_233 : (k w9 w233) = w1373 := (Eq.trans (Eq.trans (sym w9 w233) (Eq.symm (rotate w9 w191 c (Eq.trans (sym w9 c) z3_9)))) (sym w234 c))
  have z3_1199 : (k c w1199) = w1373 := (Eq.trans (Eq.trans (sym c w1199) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym c b) (Eq.refl w233))) (rotate c b w233 z3_233)) (congr (sym w233 b) (Eq.refl c))))) z9_233)
  have h1477 : H w1373 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w11 b) (Eq.refl a)) (sym w50 a)) (Eq.refl c)) (sym w191 c)) (Eq.refl b)) (sym w233 b)) (Eq.refl c)) (Eq.trans (sym w1199 c) z3_1199)) (b₂_base c d b a (b₂ c d b a (fun w l1 l2 l3 l4 => cov w l4 l3 l1 l2))))
  have h26806 : H w1401 := (lift_eq (sym w1373 w23) (child w1373 w23 h1477))
  have z55_234 : (k w55 w234) = w1381 := (Eq.trans (Eq.trans (sym w55 w234) (Eq.symm (rotate w55 w191 w9 (Eq.trans (sym w55 w9) z9_55)))) (sym w251 w9))
  have z50_55 : (k w50 w55) = w198 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w55 b) (Eq.refl w11))) (rotate w55 b w11 (Eq.trans (sym w55 w11) z11_55))) (congr (sym w11 b) (Eq.refl w55)))) (Eq.trans (sym w69 w11) z11_69))
  have z9_29 : (k w9 w29) = e := (Eq.trans (sym w9 w29) (both z3_9 (Eq.trans (sym w17 w9) z9_17)))
  have z29_115 : (k w29 w115) = e := (Eq.trans (Eq.trans (sym w29 w115) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl d)) (sym w69 d)) (Eq.refl w29)))) (path_left w23 w29 d w9 z23_29 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w29 w9) z9_29)))
  have z17_198 : (k w17 w198) = e := (Eq.trans (Eq.trans (sym w17 w198) (Eq.trans (Eq.trans (Eq.symm (congr (sym w115 c) (Eq.refl w17))) (rotate w115 c w17 (Eq.trans (sym w115 w17) z17_115))) (congr (sym w17 c) (Eq.refl w115)))) z29_115)
  have z11_530 : (k w11 w530) = w1349 := (Eq.trans (Eq.trans (sym w11 w530) (Eq.symm (rotate w11 w189 c (Eq.trans (sym w11 c) z3_11)))) (sym w1340 c))
  have z2_530 : (k b w530) = e := (Eq.trans (Eq.trans (sym b w530) (Eq.symm (congr (Eq.trans (congr (sym w59 b) (Eq.refl c)) (sym w189 c)) (Eq.refl b)))) (mid w59 c b (Eq.trans (sym w59 c) z3_59)))
  have z50_530 : (k w50 w530) = w1365 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w530 w11) z11_530) (Eq.refl b))) (rotate w530 w11 b (Eq.trans (sym w530 b) z2_530)))) (sym w1349 b))
  have z7_530 : (k w7 w530) = w1363 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w530 d) (Eq.refl b))) (rotate w530 d b (Eq.trans (sym w530 b) z2_530)))) (sym w1348 b))
  have z7_189 : (k w7 w189) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b d)) z23_28)) (path b w23 w28 d z2_23 z2_28 (Eq.trans (sym w23 d) z4_23)))
  have z3_1363 : (k c w1363) = e := (Eq.trans (Eq.trans (sym c w1363) (Eq.symm (congr (Eq.trans (congr (sym w189 c) (Eq.refl w7)) (Eq.trans (sym w530 w7) z7_530)) (Eq.refl c)))) (mid w189 w7 c (Eq.trans (sym w189 w7) z7_189)))
  have z9_189 : (k w9 w189) = e := (Eq.trans (Eq.symm (congr (sym c b) (sym w59 b))) (fork c w59 b z3_59))
  have z9_530 : (k w9 w530) = e := (Eq.trans (sym w9 w530) (both z3_9 (Eq.trans (sym w189 w9) z9_189)))
  have z18_530 : (k w18 w530) = w1364 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w9 d) z9_59)) (nest w9 d w59)) (congr (congr (sym w9 d) (Eq.refl w59)) (Eq.refl w9))) (sym w1054 w9))
  have z9_1348 : (k w9 w1348) = w1364 := (Eq.trans (Eq.trans (sym w9 w1348) (Eq.trans (Eq.trans (Eq.symm (congr (sym w530 d) (Eq.refl w9))) (rotate w530 d w9 (Eq.trans (sym w530 w9) z9_530))) (congr (sym w9 d) (Eq.refl w530)))) z18_530)
  have z2_533 : (k b w533) = e := (Eq.trans (Eq.trans (sym b w533) (Eq.symm (congr (Eq.trans (congr z23_28 (Eq.refl d)) (sym w189 d)) (Eq.refl b)))) (path_left w23 b d w28 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w23 d) z4_23) z2_28))
  have z9_533 : (k w9 w533) = w1347 := (Eq.trans (Eq.trans (rotate b c w533 z2_533) (congr (sym w533 c) (Eq.refl b))) (sym w1346 b))
  have z18_189 : (k w18 w189) = w1347 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w9 d) (Eq.refl w189))) (rotate w9 d w189 z9_189)) (congr (sym w189 d) (Eq.refl w9))) (Eq.trans (sym w533 w9) z9_533))
  have z3_1347 : (k c w1347) = e := (Eq.trans (Eq.trans (sym c w1347) (Eq.symm (congr (Eq.trans (congr (sym w533 c) (Eq.refl b)) (sym w1346 b)) (Eq.refl c)))) (mid w533 b c (Eq.trans (sym w533 b) z2_533)))
  have z78_189 : (k w78 w189) = w1361 := (Eq.trans (Eq.trans (sym w78 w189) (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w78 w59) z59_78) (Eq.refl b))) (rotate w78 w59 b (Eq.trans (sym w78 b) z2_78))))) (sym w1060 b))
  have z6_78 : (k w6 w78) = w1023 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym b a) (Eq.refl w78))) (rotate b a w78 z2_78)) (congr (sym w78 a) (Eq.refl b))) (sym w1014 b))
  have z3_568 : (k c w568) = e := (Eq.trans (Eq.trans (sym c w568) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl w6)) (sym w55 w6)) (Eq.refl c)))) (mid w23 w6 c (Eq.trans (sym w23 w6) z6_23)))
  have z21_23 : (k w21 w23) = w568 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 c) (Eq.refl w23))) (rotate w6 c w23 z6_23)) (congr (sym w23 c) (Eq.refl w6))) (sym w55 w6))
  have z6_9 : (k w6 w9) = w27 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w9 a) (Eq.refl b))) (rotate w9 a b (Eq.trans (sym w9 b) z2_9))) (congr (sym b a) (Eq.refl w9)))) (sym w17 b))
  have z2_21 : (k b w21) = w27 := (Eq.trans (Eq.trans (sym b w21) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym b a) (Eq.refl (k b c)))) (nest b a c)) (congr (Eq.trans (congr (sym b a) (Eq.refl c)) (sym w6 c)) (Eq.refl b))))) z6_9)
  have z23_27 : (k w23 w27) = e := (Eq.trans (Eq.trans (sym w23 w27) (Eq.symm (congr (Eq.trans (congr (sym w9 a) (Eq.refl b)) (sym w17 b)) (Eq.refl w23)))) (path_middle b w23 w9 a z2_23 z2_9 (Eq.trans (sym w23 a) z1_23)))
  have z2_568 : (k b w568) = e := (Eq.trans (Eq.trans (sym b w568) (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w21) z21_23) (Eq.refl b))) (rotate w23 w21 b (Eq.trans (sym w23 b) z2_23))) (congr z2_21 (Eq.refl w23)))) (Eq.trans (sym w27 w23) z23_27))
  have z78_568 : (k w78 w568) = e := (Eq.trans (Eq.symm (congr (Eq.trans (congr (sym w11 b) (Eq.refl c)) (Eq.trans (sym w50 c) z3_50)) (Eq.refl w568))) (path_middle c w568 w11 b z3_568 z3_11 (Eq.trans (sym w568 b) z2_568)))
  have z55_1023 : (k w55 w1023) = e := (Eq.trans (Eq.trans (sym w55 w1023) (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w78 w6) z6_78) (Eq.refl w55))) (rotate w78 w6 w55 (Eq.trans (sym w78 w55) z55_78))) (congr (sym w55 w6) (Eq.refl w78)))) (Eq.trans (sym w568 w78) z78_568))
  have z18_69 : (k w18 w69) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k d w9)) (Eq.trans (sym w23 w9) z9_23))) (fork d w23 w9 z4_23))
  have z69_78 : (k w69 w78) = e := (Eq.trans (sym w69 w78) (both z3_69 z18_69))
  have z5_17 : (k w5 w17) = w31 := (Eq.trans (nest a d w9) (sym w19 a))
  have z6_31 : (k w6 w31) = w101 := (Eq.trans (Eq.trans (sym w6 w31) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.trans (sym w6 w5) z5_6) (Eq.refl w17))) (rotate w6 w5 w17 z6_17)) (congr (Eq.trans (sym w17 w5) z5_17) (Eq.refl w6))))) (Eq.trans (sym w23 w17) z17_23))
  have z1_100 : (k a w100) = w101 := (Eq.trans (Eq.trans (sym a w100) (Eq.symm (Eq.trans (rotate a b w31 z1_31) (congr (sym w31 b) (Eq.refl a))))) z6_31)
  have z9_31 : (k w9 w31) = e := (Eq.trans (Eq.trans (sym w9 w31) (Eq.symm (congr (sym w19 a) (Eq.refl w9)))) (mid w5 a w9 (Eq.trans (sym w5 a) z1_5)))
  have z31_78 : (k w31 w78) = e := (Eq.trans (Eq.trans (sym w31 w78) (Eq.symm (congr (Eq.trans (congr (sym w9 d) (Eq.refl c)) (sym w18 c)) (Eq.refl w31)))) (path_left w9 w31 c d z9_31 (Eq.trans (sym w9 c) z3_9) (Eq.trans (sym w31 d) z4_31)))
  have z78_101 : (k w78 w101) = e := (Eq.trans (Eq.trans (sym w78 w101) (Eq.symm (congr (Eq.trans (congr (sym w31 b) (Eq.refl a)) (Eq.trans (sym w100 a) z1_100)) (Eq.refl w78)))) (path_left w31 w78 a b z31_78 (Eq.trans (sym w31 a) z1_31) (Eq.trans (sym w78 b) z2_78)))
  have z69_1014 : (k w69 w1014) = e := (Eq.trans (Eq.trans (sym w69 w1014) (Eq.trans (Eq.trans (Eq.symm (congr (sym w78 a) (Eq.refl w69))) (rotate w78 a w69 (Eq.trans (sym w78 w69) z69_78))) (congr (sym w69 a) (Eq.refl w78)))) (Eq.trans (sym w101 w78) z78_101))
  have h13632 : H w1361 := (lift_eq (Eq.trans (congr z55_1014 (Eq.refl b)) (sym w1060 b)) (hall w1014 b w55 (lift_eq (Eq.symm (Eq.trans (congr (sym w1014 b) (Eq.refl w55)) (Eq.trans (sym w1023 w55) z55_1023))) hz) (lift_eq (Eq.symm z69_1014) hz)))
  have h13626 : H w1364 := (lift_eq (Eq.trans (sym w530 w18) z18_530) (hall w189 w18 c (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w189 w18) z18_189) (Eq.refl c)) (Eq.trans (sym w1347 c) z3_1347))) hz) (lift_eq (Eq.symm (Eq.trans (congr (sym w18 c) (Eq.refl w189)) z78_189)) h13632)))
  have z3_530 : (k c w530) = e := (Eq.trans (sym c w530) (rep_l c w189))
  have z3_1348 : (k c w1348) = w1349 := (Eq.trans (Eq.trans (sym c w1348) (Eq.symm (Eq.trans (rotate c d w530 z3_530) (congr (sym w530 d) (Eq.refl c))))) z11_530)
  have h5107 : H w1365 := (lift_eq (Eq.trans (congr z3_1348 (Eq.refl b)) (sym w1349 b)) (hall w1348 b c (lift_eq (Eq.symm (Eq.trans (congr (sym w1348 b) (Eq.refl c)) (Eq.trans (sym w1363 c) z3_1363))) hz) (lift_eq (Eq.symm z9_1348) h13626)))
  have h13639 : H w1381 := (lift_eq (Eq.trans (congr z17_50 (Eq.refl w55)) (Eq.trans (sym w234 w55) z55_234)) (hall w50 w55 w17 (lift_eq (Eq.symm (Eq.trans (congr z50_55 (Eq.refl w17)) (Eq.trans (sym w198 w17) z17_198))) hz) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w55 w17) z17_55) (Eq.refl w50)) (Eq.trans (sym w530 w50) z50_530))) h5107)))
  have h26803 : H w1407 := (lift_eq (Eq.trans (congr z23_234 (Eq.refl c)) (sym w1380 c)) (hall w234 c w23 (lift_eq (Eq.symm (Eq.trans (congr (sym w234 c) (Eq.refl w23)) (sym w1373 w23))) h26806) (lift_eq (Eq.symm z55_234) h13639)))
  have z4_1380 : (k d w1380) = e := (Eq.trans (Eq.trans (sym d w1380) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w234 d) (Eq.refl w6)) (sym w1374 w6)) (Eq.refl a)) (Eq.trans (sym w1378 a) z1_1378)) (Eq.refl d)))) (star w234 w6 a d (Eq.trans (sym w234 w6) z6_234) (Eq.trans (sym w234 a) z1_234) (Eq.trans (sym w6 a) z1_6)).1)
  have h9807 : H w1380 := cov w1380 (lift_eq (Eq.symm (Eq.trans (sym w1380 a) z1_1380)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1380 b) z2_1380)) hz) (lift_eq (Eq.symm (sym w1380 c)) h26803) (lift_eq (Eq.symm (Eq.trans (sym w1380 d) z4_1380)) hz)
  have z17_197 : (k w17 w197) = w1196 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w197 a) (Eq.refl w9))) (rotate w197 a w9 (Eq.trans (sym w197 w9) z9_197))) (congr (sym w9 a) (Eq.refl w197)))) (Eq.trans (sym w250 w9) z9_250))
  have h2089 : H w1196 := (lift_eq (Eq.trans (congr z23_50 (Eq.refl w17)) (Eq.trans (sym w197 w17) z17_197)) (hall w50 w17 w23 (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w50 w17) z17_50) (Eq.refl w23)) (Eq.trans (sym w234 w23) z23_234))) h9807) (lift_eq (Eq.symm (Eq.trans (congr z17_23 (Eq.refl w50)) (Eq.trans (sym w101 w50) z50_101))) h1982)))
  have z3_1172 : (k c w1172) = e := (Eq.trans (sym c w1172) (rep_l c w250))
  have h809 : H w1172 := cov w1172 (lift_eq (Eq.symm (sym w1172 a)) h2076) (lift_eq (Eq.symm (sym w1172 b)) h2089) (lift_eq (Eq.symm (Eq.trans (sym w1172 c) z3_1172)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1172 d) z4_1172)) hz)
  have h402 : H w250 := cov w250 (lift_eq (Eq.symm (Eq.trans (sym w250 a) z1_250)) hz) (lift_eq (Eq.symm (Eq.trans (sym w250 b) z2_250)) hz) (lift_eq (Eq.symm (sym w250 c)) h809) (lift_eq (Eq.symm (Eq.trans (sym w250 d) z4_250)) hz)
  have z2_197 : (k b w197) = e := (Eq.trans (sym b w197) (rep_l b w61))
  have z1_1197 : (k a w1197) = e := (Eq.trans (sym a w1197) (rep_l a w615))
  have h2118 : H w1198 := (lift_eq (congr (Eq.refl b) (congr (Eq.refl a) (congr (Eq.refl c) (congr (Eq.refl b) (congr (Eq.refl d) (congr (Eq.refl c) z1_22)))))) (permuted_tail a d c b (fun w l1 l2 l3 l4 => cov w l1 l4 l3 l2)))
  have z9_614 : (k w9 w614) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b c)) (sym w210 c))) (fork b w210 c z2_210))
  have z9_10 : (k w9 w10) = w29 := (Eq.trans (Eq.trans (sym w9 w10) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w9 a) (Eq.refl c))) (rotate w9 a c (Eq.trans (sym w9 c) z3_9))) (congr (sym c a) (Eq.refl w9))))) (sym w17 c))
  have z3_29 : (k c w29) = e := (Eq.trans (sym c w29) (rep_l c w17))
  have z29_61 : (k w29 w61) = e := (Eq.trans (Eq.trans (sym w29 w61) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl d)) (sym w55 d)) (Eq.refl w29)))) (path_left w23 w29 d c z23_29 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w29 c) z3_29)))
  have z10_615 : (k w10 w615) = w1408 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl (k c w197)))) (nest c a w197)) (congr (congr (sym c a) (Eq.refl w197)) (Eq.refl c))) (sym w1173 c))
  have h2124 : H w1408 := (lift_eq (Eq.trans (congr z9_61 (Eq.refl w10)) (Eq.trans (sym w615 w10) z10_615)) (hall w61 w10 w9 (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w61 w10) z10_61) (Eq.refl w9)) (Eq.trans (sym w614 w9) z9_614))) hz) (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (sym w10 w9) z9_10) (Eq.refl w61)) z29_61)) hz)))
  have z3_615 : (k c w615) = e := (Eq.trans (sym c w615) (rep_l c w197))
  have z3_1197 : (k c w1197) = w1408 := (Eq.trans (Eq.trans (sym c w1197) (Eq.trans (Eq.trans (Eq.symm (congr (sym w615 a) (Eq.refl c))) (rotate w615 a c (Eq.trans (sym w615 c) z3_615))) (congr (sym c a) (Eq.refl w615)))) z10_615)
  have z12_61 : (k w12 w61) = e := (both z3_61 z5_61)
  have z2_1309 : (k b w1309) = e := (Eq.trans (Eq.trans (sym b w1309) (Eq.symm (congr (Eq.trans (congr (sym w61 b) (Eq.refl w12)) (Eq.trans (sym w197 w12) z12_197)) (Eq.refl b)))) (mid w61 w12 b (Eq.trans (sym w61 w12) z12_61)))
  have z3_1309 : (k c w1309) = e := (Eq.trans (Eq.trans (sym c w1309) (Eq.symm (congr (Eq.trans (congr (sym w197 c) (Eq.refl w5)) (Eq.trans (sym w615 w5) z5_615)) (Eq.refl c)))) (mid w197 w5 c (Eq.trans (sym w197 w5) z5_197)))
  have z4_1309 : (k d w1309) = e := (Eq.trans (sym d w1309) (rep_l d w1197))
  have h2132 : H w1309 := cov w1309 (lift_eq (Eq.symm (Eq.trans (sym w1309 a) z1_1309)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1309 b) z2_1309)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1309 c) z3_1309)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1309 d) z4_1309)) hz)
  have h810 : H w1197 := cov w1197 (lift_eq (Eq.symm (Eq.trans (sym w1197 a) z1_1197)) hz) (lift_eq (Eq.symm (sym w1197 b)) h2118) (lift_eq (Eq.symm (Eq.trans (sym w1197 c) z3_1197)) h2124) (lift_eq (Eq.symm (sym w1197 d)) h2132)
  have h403 : H w615 := cov w615 (lift_eq (Eq.symm (sym w615 a)) h810) (lift_eq (Eq.symm (Eq.trans (sym w615 b) z2_615)) hz) (lift_eq (Eq.symm (Eq.trans (sym w615 c) z3_615)) hz) (lift_eq (Eq.symm (Eq.trans (sym w615 d) z4_615)) hz)
  have h186 : H w197 := cov w197 (lift_eq (Eq.symm (sym w197 a)) h402) (lift_eq (Eq.symm (Eq.trans (sym w197 b) z2_197)) hz) (lift_eq (Eq.symm (sym w197 c)) h403) (lift_eq (Eq.symm (Eq.trans (sym w197 d) z4_197)) hz)
  have h71 : H w61 := cov w61 (lift_eq (Eq.symm (sym w61 a)) h182) (lift_eq (Eq.symm (sym w61 b)) h186) (lift_eq (Eq.symm (Eq.trans (sym w61 c) z3_61)) hz) (lift_eq (Eq.symm (Eq.trans (sym w61 d) z4_61)) hz)
  have h32 : H w55 := cov w55 (lift_eq (Eq.symm (sym w55 a)) h66) (lift_eq (Eq.symm (sym w55 b)) h68) (lift_eq (Eq.symm (Eq.trans (sym w55 c) z3_55)) hz) (lift_eq (Eq.symm (sym w55 d)) h71)
  have h15 : H w23 := cov w23 (lift_eq (Eq.symm (Eq.trans (sym w23 a) z1_23)) hz) (lift_eq (Eq.symm (Eq.trans (sym w23 b) z2_23)) hz) (lift_eq (Eq.symm (sym w23 c)) h32) (lift_eq (Eq.symm (Eq.trans (sym w23 d) z4_23)) hz)
  exact (lift_eq (Eq.symm (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22))) h15)

end UniversalInvolutionGroup.ColourDescent.Atom
