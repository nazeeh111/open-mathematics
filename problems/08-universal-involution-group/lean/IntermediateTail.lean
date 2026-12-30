import BaseTail

/-!
The intermediate conclusion reused after permuting the marking.

These are straight-line proof terms. A w-index names a normalized
bracket value. Each z-line proves an ordinary equality. An h-index
matches a row of center-proof.json where applicable. The search and
its normalization are outside the trusted base.
-/

namespace UniversalInvolutionGroup.ColourDescent.Atom

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem permuted_tail (a b c d : Atom) (cov : Covers a b c d) :
    H (k d (k a (k c (k d (k b (k c (k a (k b (k a d))))))))) := by
  let w5 := k a d
  let w6 := k a b
  let w7 := k b d
  let w8 := k b w5
  let w9 := k b c
  let w10 := k a c
  let w11 := k c d
  let w12 := k c w5
  let w14 := k d w10
  let w15 := k a w12
  let w18 := k d w9
  let w19 := k w5 w9
  let w21 := k c w6
  let w22 := k d w6
  let w23 := k a w8
  let w24 := k w6 w12
  let w28 := k b w10
  let w31 := k a w19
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
  let w52 := k d w48
  let w53 := k w5 w48
  let w55 := k c w23
  let w56 := k w8 w10
  let w58 := k w10 w22
  let w59 := k a w55
  let w61 := k d w55
  let w62 := k b w14
  let w63 := k w6 w14
  let w67 := k w5 w24
  let w69 := k b w55
  let w70 := k b w67
  let w72 := k d w21
  let w106 := k a w18
  let w107 := k d w19
  let w108 := k w7 w19
  let w115 := k d w69
  let w117 := k w5 w69
  let w128 := k c w117
  let w129 := k d w28
  let w146 := k c w14
  let w163 := k a w62
  let w164 := k w5 w62
  let w183 := k a w129
  let w191 := k a w50
  let w197 := k b w61
  let w198 := k c w115
  let w203 := k b w38
  let w206 := k w5 w203
  let w207 := k w22 w38
  let w210 := k a w61
  let w214 := k d w58
  let w215 := k w11 w58
  let w216 := k d w59
  let w218 := k c w216
  let w243 := k d w191
  let w247 := k w6 w243
  let w250 := k a w197
  let w393 := k w8 w41
  let w450 := k w8 w129
  let w470 := k a w72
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
  let w614 := k c w210
  let w619 := k b w614
  let w625 := k a w619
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
  let w927 := k a w198
  let w955 := k b w647
  let w965 := k d w927
  let w1161 := k w23 w647
  let w1164 := k d w393
  let w1165 := k d w128
  let w1598 := k w7 w183
  let w2314 := k b w649
  let w2315 := k d w450
  let w2324 := k w5 w108
  have z1_5 : (k a w5) = e := (Eq.trans (sym a w5) (rep_l a d))
  have z2_23 : (k b w23) = e := (Eq.trans (Eq.trans (sym b w23) (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl b)))) (mid w5 a b (Eq.trans (sym w5 a) z1_5)))
  have z9_23 : (k w9 w23) = w69 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl b))) (rotate w23 c b (Eq.trans (sym w23 b) z2_23)))) (sym w55 b))
  have z5_8 : (k w5 w8) = e := (Eq.trans (Eq.trans (sym w5 w8) (Eq.symm (congr (sym w5 b) (Eq.refl w5)))) (rep_l w5 b))
  have z5_23 : (k w5 w23) = e := (Eq.trans (sym w5 w23) (both z1_5 (Eq.trans (sym w8 w5) z5_8)))
  have z19_23 : (k w19 w23) = w117 := (Eq.trans (Eq.trans (rotate w5 w9 w23 z5_23) (congr (Eq.trans (sym w23 w9) z9_23) (Eq.refl w5))) (sym w69 w5))
  have z4_23 : (k d w23) = e := (Eq.trans (Eq.trans (sym d w23) (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl a)) (sym w8 a)) (Eq.refl d)))) (top_pair a d b))
  have z4_18 : (k d w18) = e := (Eq.trans (sym d w18) (rep_l d w9))
  have z4_5 : (k d w5) = e := (Eq.trans (Eq.trans (sym d w5) (Eq.symm (congr (sym d a) (Eq.refl d)))) (rep_l d a))
  have z5_18 : (k w5 w18) = w107 := (Eq.trans (Eq.trans (sym w5 w18) (Eq.symm (rotate w5 w9 d (Eq.trans (sym w5 d) z4_5)))) (sym w19 d))
  have z4_106 : (k d w106) = w107 := (Eq.trans (Eq.trans (sym d w106) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w18))) (rotate d a w18 z4_18)) (congr (sym w18 a) (Eq.refl d))))) z5_18)
  have z1_23 : (k a w23) = e := (Eq.trans (sym a w23) (rep_l a w8))
  have z23_107 : (k w23 w107) = e := (Eq.trans (Eq.trans (sym w23 w107) (Eq.symm (congr (Eq.trans (congr (sym w18 a) (Eq.refl d)) (Eq.trans (sym w106 d) z4_106)) (Eq.refl w23)))) (path_middle d w23 w18 a z4_23 z4_18 (Eq.trans (sym w23 a) z1_23)))
  have z4_117 : (k d w117) = e := (Eq.trans (Eq.trans (sym d w117) (Eq.trans (Eq.symm (congr (Eq.trans (sym w23 w19) z19_23) (Eq.refl d))) (rotate w23 w19 d (Eq.trans (sym w23 d) z4_23)))) (Eq.trans (sym w107 w23) z23_107))
  have z11_117 : (k w11 w117) = w1165 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w117 c) (Eq.refl d))) (rotate w117 c d (Eq.trans (sym w117 d) z4_117))) (congr (sym d c) (Eq.refl w117)))) (sym w128 d))
  have z8_23 : (k w8 w23) = e := (Eq.trans (Eq.trans (sym w8 w23) (Eq.symm (congr (sym w8 a) (Eq.refl w8)))) (rep_l w8 a))
  have z8_34 : (k w8 w34) = e := (Eq.trans (Eq.trans (sym w8 w34) (Eq.symm (congr (sym w8 c) (Eq.refl w8)))) (rep_l w8 c))
  have z23_34 : (k w23 w34) = w393 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w8 a) (Eq.refl w34))) (rotate w8 a w34 z8_34)) (congr (sym w34 a) (Eq.refl w8))) (sym w41 w8))
  have z8_55 : (k w8 w55) = w393 := (Eq.trans (Eq.trans (sym w8 w55) (Eq.trans (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl w8))) (rotate w23 c w8 (Eq.trans (sym w23 w8) z8_23))) (congr (sym w8 c) (Eq.refl w23)))) (Eq.trans (sym w34 w23) z23_34))
  have z1_393 : (k a w393) = e := (Eq.trans (Eq.trans (sym a w393) (Eq.symm (congr (Eq.trans (congr (sym w34 a) (Eq.refl w8)) (sym w41 w8)) (Eq.refl a)))) (mid w34 w8 a (Eq.trans (sym w34 w8) z8_34)))
  have z2_9 : (k b w9) = e := (Eq.trans (sym b w9) (rep_l b c))
  have z8_9 : (k w8 w9) = w35 := (Eq.trans (Eq.trans (rotate b w5 w9 z2_9) (congr (sym w9 w5) (Eq.refl b))) (sym w19 b))
  have z2_34 : (k b w34) = w35 := (Eq.trans (Eq.trans (sym b w34) (Eq.symm (Eq.trans (nest b w5 c) (congr (sym w8 c) (Eq.refl b))))) z8_9)
  have z23_35 : (k w23 w35) = e := (Eq.trans (Eq.trans (sym w23 w35) (Eq.symm (congr (Eq.trans (congr (sym w9 w5) (Eq.refl b)) (sym w19 b)) (Eq.refl w23)))) (path_middle b w23 w9 w5 z2_23 z2_9 (Eq.trans (sym w23 w5) z5_23)))
  have z2_393 : (k b w393) = e := (Eq.trans (Eq.trans (sym b w393) (Eq.trans (Eq.trans (Eq.symm (congr z23_34 (Eq.refl b))) (rotate w23 w34 b (Eq.trans (sym w23 b) z2_23))) (congr z2_34 (Eq.refl w23)))) (Eq.trans (sym w35 w23) z23_35))
  have z3_393 : (k c w393) = e := (Eq.trans (Eq.trans (sym c w393) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w8 c) (Eq.refl a)) (sym w34 a)) (Eq.refl w8)) (sym w41 w8)) (Eq.refl c)))) (top_pair w8 c a))
  have z11_23 : (k w11 w23) = w61 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl d))) (rotate w23 c d (Eq.trans (sym w23 d) z4_23))) (congr (sym d c) (Eq.refl w23)))) (sym w55 d))
  have z4_11 : (k d w11) = e := (Eq.trans (Eq.trans (sym d w11) (Eq.symm (congr (sym d c) (Eq.refl d)))) (rep_l d c))
  have z5_61 : (k w5 w61) = e := (Eq.trans (Eq.symm (congr (sym d a) (Eq.trans (sym w23 w11) z11_23))) (path d w23 w11 a z4_23 z4_11 (Eq.trans (sym w23 a) z1_23)))
  have z4_197 : (k d w197) = e := (Eq.trans (Eq.trans (sym d w197) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl b)) (sym w61 b)) (Eq.refl d)))) (path_left w23 d b w11 (Eq.trans (sym w23 d) z4_23) (Eq.trans (sym w23 b) z2_23) z4_11))
  have z1_6 : (k a w6) = e := (Eq.trans (sym a w6) (rep_l a b))
  have z5_6 : (k w5 w6) = w23 := (Eq.trans (Eq.trans (nest a d b) (congr (sym w5 b) (Eq.refl a))) (sym w8 a))
  have z1_22 : (k a w22) = w23 := (Eq.trans (Eq.trans (sym a w22) (Eq.symm (Eq.trans (rotate a d w6 z1_6) (congr (sym w6 d) (Eq.refl a))))) z5_6)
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
  have z10_23 : (k w10 w23) = w59 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w23 c) (Eq.refl a))) (rotate w23 c a (Eq.trans (sym w23 a) z1_23)))) (sym w55 a))
  have z1_56 : (k a w56) = w59 := (Eq.trans (Eq.trans (sym a w56) (Eq.symm (Eq.trans (nest a c w8) (congr (sym w10 w8) (Eq.refl a))))) z10_23)
  have z10_37 : (k w10 w37) = w649 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w37 c) (Eq.refl a))) (rotate w37 c a (Eq.trans (sym w37 a) z1_37)))) (sym w647 a))
  have z1_10 : (k a w10) = e := (Eq.trans (sym a w10) (rep_l a c))
  have z4_37 : (k d w37) = e := (Eq.trans (sym d w37) (rep_l d w8))
  have z5_649 : (k w5 w649) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a d)) (Eq.trans (sym w37 w10) z10_37))) (path a w37 w10 d z1_37 z1_10 (Eq.trans (sym w37 d) z4_37)))
  have z2_37 : (k b w37) = e := (Eq.trans (Eq.trans (sym b w37) (Eq.symm (congr (Eq.trans (congr (sym w5 b) (Eq.refl d)) (sym w8 d)) (Eq.refl b)))) (mid w5 d b (Eq.trans (sym w5 d) z4_5)))
  have z28_37 : (k w28 w37) = w2314 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w37 w10) z10_37) (Eq.refl b))) (rotate w37 w10 b (Eq.trans (sym w37 b) z2_37)))) (sym w649 b))
  have z4_129 : (k d w129) = e := (Eq.trans (sym d w129) (rep_l d w28))
  have z37_129 : (k w37 w129) = w2315 := (Eq.trans (Eq.trans (rotate d w8 w129 z4_129) (congr (sym w129 w8) (Eq.refl d))) (sym w450 d))
  have z4_2314 : (k d w2314) = w2315 := (Eq.trans (Eq.trans (sym d w2314) (Eq.trans (Eq.symm (congr (Eq.trans (sym w37 w28) z28_37) (Eq.refl d))) (rotate w37 w28 d (Eq.trans (sym w37 d) z4_37)))) (Eq.trans (sym w129 w37) z37_129))
  have z1_2314 : (k a w2314) = e := (Eq.trans (Eq.trans (sym a w2314) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w37 w10) z10_37) (Eq.refl b)) (sym w649 b)) (Eq.refl a)))) (path_left w37 a b w10 (Eq.trans (sym w37 a) z1_37) (Eq.trans (sym w37 b) z2_37) z1_10))
  have z4_7 : (k d w7) = e := (Eq.trans (Eq.trans (sym d w7) (Eq.symm (congr (sym d b) (Eq.refl d)))) (rep_l d b))
  have z5_7 : (k w5 w7) = w37 := (Eq.trans (Eq.trans (sym w5 w7) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 b) (Eq.refl d))) (rotate w5 b d (Eq.trans (sym w5 d) z4_5))) (congr (sym d b) (Eq.refl w5))))) (sym w8 d))
  have z4_36 : (k d w36) = w37 := (Eq.trans (Eq.trans (sym d w36) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w7))) (rotate d a w7 z4_7)) (congr (sym w7 a) (Eq.refl d))))) z5_7)
  have z2_28 : (k b w28) = e := (Eq.trans (sym b w28) (rep_l b w10))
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
  have z12_23 : (k w12 w23) = w67 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) z5_6)) (nest w5 c w6)) (congr (Eq.trans (congr (sym w5 c) (Eq.refl w6)) (sym w12 w6)) (Eq.refl w5))) (sym w24 w5))
  have z5_55 : (k w5 w55) = w67 := (Eq.trans (Eq.trans (sym w5 w55) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w23))) (rotate w5 c w23 z5_23)) (congr (sym w23 c) (Eq.refl w5))))) z12_23)
  have z1_38 : (k a w38) = e := (Eq.trans (sym a w38) (rep_l a w11))
  have z23_38 : (k w23 w38) = w210 := (Eq.trans (Eq.trans (nest a w8 w11) (congr (Eq.trans (sym w23 w11) z11_23) (Eq.refl a))) (sym w61 a))
  have z1_207 : (k a w207) = w210 := (Eq.trans (Eq.trans (sym a w207) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr z1_22 (Eq.refl w38))) (rotate a w22 w38 z1_38)) (congr (sym w38 w22) (Eq.refl a))))) z23_38)
  have z5_22 : (k w5 w22) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k a d)) (sym w6 d))) (fork a w6 d z1_6))
  have z12_22 : (k w12 w22) = w53 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl w22))) (rotate w5 c w22 z5_22)) (congr (sym w22 c) (Eq.refl w5))) (sym w48 w5))
  have z4_22 : (k d w22) = e := (Eq.trans (sym d w22) (rep_l d w6))
  have z1_49 : (k a w49) = e := (Eq.trans (sym a w49) (rep_l a w48))
  have z5_49 : (k w5 w49) = w747 := (Eq.trans (nest a d w48) (sym w53 a))
  have z1_722 : (k a w722) = w747 := (Eq.trans (Eq.trans (sym a w722) (Eq.trans (Eq.symm (congr (sym w49 d) (Eq.refl a))) (rotate w49 d a (Eq.trans (sym w49 a) z1_49)))) z5_49)
  have h192 : H w747 := (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 d) (Eq.refl c)) (sym w22 c)) (Eq.refl a)) (sym w48 a)) (Eq.refl d)) (sym w49 d)) (Eq.refl a)) (Eq.trans (sym w722 a) z1_722)) (b₂_base a b d c (b₂ a b d c (fun w l1 l2 l3 l4 => cov w l1 l2 l4 l3))))
  have h182 : H w210 := (lift_eq (Eq.symm (Eq.trans (Eq.trans (Eq.symm (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym d c) (Eq.refl a)) (sym w11 a)) (Eq.refl w22)) (sym w38 w22)) (Eq.refl a)) (Eq.trans (sym w207 a) z1_207))) (class_two d a w22 c z4_22 (Eq.trans (congr (sym d a) (Eq.refl w22)) z5_22) (Eq.trans (congr z1_22 (Eq.refl d)) (Eq.trans (sym w23 d) z4_23))).2.2) (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym d a) (Eq.refl c)) (sym w5 c)) (Eq.refl w22)) z12_22) (Eq.refl a)) (sym w53 a)))) h192)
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
  have z6_210 : (k w6 w210) = e := (Eq.trans (Eq.trans (sym w6 w210) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 d) (Eq.refl a)) (Eq.trans (sym w22 a) z1_22)) (Eq.refl w11)) (Eq.trans (sym w23 w11) z11_23)) (Eq.refl a)) (sym w61 a)) (Eq.refl w6)))) (matching_a w6 a d w11 (Eq.trans (sym w6 a) z1_6) z4_11))
  have z3_625 : (k c w625) = e := (Eq.trans (Eq.trans (sym c w625) (Eq.symm (congr (Eq.trans (congr (sym w210 c) (Eq.refl w6)) (Eq.trans (sym w614 w6) z6_614)) (Eq.refl c)))) (mid w210 w6 c (Eq.trans (sym w210 w6) z6_210)))
  have z11_22 : (k w11 w22) = w52 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w22 c) (Eq.refl d))) (rotate w22 c d (Eq.trans (sym w22 d) z4_22))) (congr (sym d c) (Eq.refl w22)))) (sym w48 d))
  have z22_58 : (k w22 w58) = e := (Eq.trans (Eq.trans (sym w22 w58) (Eq.symm (congr (sym w22 w10) (Eq.refl w22)))) (rep_l w22 w10))
  have z3_52 : (k c w52) = e := (Eq.trans (Eq.trans (sym c w52) (Eq.symm (congr (Eq.trans (congr (sym w22 c) (Eq.refl d)) (sym w48 d)) (Eq.refl c)))) (mid w22 d c (Eq.trans (sym w22 d) z4_22)))
  have z10_52 : (k w10 w52) = w734 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym c a) (Eq.refl w52))) (rotate c a w52 z3_52)) (congr (sym w52 a) (Eq.refl c))) (sym w554 c))
  have z4_52 : (k d w52) = e := (Eq.trans (sym d w52) (rep_l d w48))
  have z14_22 : (k w14 w22) = w214 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w22 w10) (Eq.refl d))) (rotate w22 w10 d (Eq.trans (sym w22 d) z4_22)))) (sym w58 d))
  have z3_10 : (k c w10) = e := (Eq.trans (Eq.trans (sym c w10) (Eq.symm (congr (sym c a) (Eq.refl c)))) (rep_l c a))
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
  have z1_206 : (k a w206) = w210 := (Eq.trans (Eq.trans (sym a w206) (Eq.symm (Eq.trans (rotate a w8 w38 z1_38) (congr (Eq.trans (sym w38 w8) z8_38) (Eq.refl a))))) z23_38)
  have z2_210 : (k b w210) = e := (Eq.trans (Eq.trans (sym b w210) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w38 b) (Eq.refl w5)) (sym w203 w5)) (Eq.refl a)) (Eq.trans (sym w206 a) z1_206)) (Eq.refl b)))) (star w38 w5 a b (Eq.trans (sym w38 w5) z5_38) (Eq.trans (sym w38 a) z1_38) (Eq.trans (sym w5 a) z1_5)).1)
  have z3_619 : (k c w619) = e := (Eq.trans (Eq.trans (sym c w619) (Eq.symm (congr (Eq.trans (congr (sym w210 c) (Eq.refl b)) (sym w614 b)) (Eq.refl c)))) (mid w210 b c (Eq.trans (sym w210 b) z2_210)))
  have z9_210 : (k w9 w210) = w619 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w210 c) (Eq.refl b))) (rotate w210 c b (Eq.trans (sym w210 b) z2_210)))) (sym w614 b))
  have z18_210 : (k w18 w210) = w668 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (Eq.trans (sym w210 w9) z9_210) (Eq.refl d))) (rotate w210 w9 d (Eq.trans (sym w210 d) z4_210)))) (sym w619 d))
  have z9_55 : (k w9 w55) = e := (Eq.trans (Eq.symm (congr (Eq.refl (k b c)) (sym w23 c))) (fork b w23 c z2_23))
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
  have h471 : H w67 := (lift_eq z5_55 (hall d w55 a (lift_eq (Eq.symm (sym w61 a)) h182) (lift_eq (Eq.symm (Eq.trans (congr (sym w55 a) (Eq.refl d)) (sym w59 d))) h167)))
  have h1881 : H w70 := (lift_eq (sym w67 b) (child w67 b h471))
  have h1880 : H w117 := (lift_eq (Eq.trans (congr (sym w55 b) (Eq.refl w5)) (sym w69 w5)) (hall b w5 w55 (lift_eq (Eq.symm z8_55) h2128) (lift_eq (Eq.symm (Eq.trans (congr z5_55 (Eq.refl b)) (sym w67 b))) h1881)))
  have h9853 : H w1165 := (lift_eq (Eq.trans (sym w117 w11) z11_117) (child w117 w11 h1880))
  have z5_11 : (k w5 w11) = w39 := (Eq.trans (Eq.trans (sym w5 w11) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w5 c) (Eq.refl d))) (rotate w5 c d (Eq.trans (sym w5 d) z4_5))) (congr (sym d c) (Eq.refl w5))))) (sym w12 d))
  have z4_38 : (k d w38) = w39 := (Eq.trans (Eq.trans (sym d w38) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w11))) (rotate d a w11 z4_11)) (congr (sym w11 a) (Eq.refl d))))) z5_11)
  have z23_39 : (k w23 w39) = e := (Eq.trans (Eq.trans (sym w23 w39) (Eq.symm (congr (Eq.trans (congr (sym w11 a) (Eq.refl d)) (Eq.trans (sym w38 d) z4_38)) (Eq.refl w23)))) (path_middle d w23 w11 a z4_23 z4_11 (Eq.trans (sym w23 a) z1_23)))
  have z3_39 : (k c w39) = e := (Eq.trans (Eq.trans (sym c w39) (Eq.symm (congr (Eq.trans (congr (sym w5 c) (Eq.refl d)) (sym w12 d)) (Eq.refl c)))) (mid w5 d c (Eq.trans (sym w5 d) z4_5)))
  have z39_69 : (k w39 w69) = e := (Eq.trans (Eq.trans (sym w39 w69) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl w39)))) (path_left w23 w39 b c z23_39 (Eq.trans (sym w23 b) z2_23) (Eq.trans (sym w39 c) z3_39)))
  have z3_69 : (k c w69) = e := (Eq.trans (Eq.trans (sym c w69) (Eq.symm (congr (Eq.trans (congr (sym w23 c) (Eq.refl b)) (sym w55 b)) (Eq.refl c)))) (mid w23 b c (Eq.trans (sym w23 b) z2_23)))
  have z11_69 : (k w11 w69) = w198 := (Eq.trans (Eq.trans (rotate c d w69 z3_69) (congr (sym w69 d) (Eq.refl c))) (sym w115 c))
  have z4_198 : (k d w198) = e := (Eq.trans (Eq.trans (sym d w198) (Eq.symm (congr (Eq.trans (congr (sym w69 d) (Eq.refl c)) (sym w115 c)) (Eq.refl d)))) (mid w69 c d (Eq.trans (sym w69 c) z3_69)))
  have z5_198 : (k w5 w198) = w965 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym d a) (Eq.refl w198))) (rotate d a w198 z4_198)) (congr (sym w198 a) (Eq.refl d))) (sym w927 d))
  have h2040 : H w965 := (lift_eq (Eq.trans (congr z11_69 (Eq.refl w5)) (Eq.trans (sym w198 w5) z5_198)) (hall w69 w5 w11 (lift_eq (Eq.symm (Eq.trans (congr (sym w69 w5) (Eq.refl w11)) (Eq.trans (sym w117 w11) z11_117))) h9853) (lift_eq (Eq.symm (Eq.trans (congr z5_11 (Eq.refl w69)) z39_69)) hz)))
  exact h2040

end UniversalInvolutionGroup.ColourDescent.Atom
