import HyperRules

/-!
Fourth-tail proof for the word 0120320. The only exceptional leaf
uses special_tail. All other leaves reduce by the local rules.

These are straight-line proof terms. A w-index names a normalized
bracket value. Each z-line proves an ordinary equality. An h-index
matches a row of center-proof.json where applicable. The search and
its normalization are outside the trusted base.
-/

namespace UniversalInvolutionGroup.ColourDescent.Atom

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem b₂ (a b c d : Atom) (cov : Covers a b c d) :
    H (k (k (k (k (k (k a b) c) a) d) c) a) := by
  let w6 := k a b
  let w9 := k b c
  let w10 := k a c
  let w11 := k c d
  let w18 := k d w9
  let w21 := k c w6
  let w22 := k d w6
  let w28 := k b w10
  let w38 := k a w11
  let w48 := k c w22
  let w49 := k a w48
  let w57 := k a w21
  let w187 := k d w57
  let w203 := k b w38
  let w316 := k w21 w38
  let w354 := k w10 w203
  let w355 := k c w187
  let w356 := k a w316
  let w743 := k w11 w49
  let w1690 := k w21 w743
  let w1710 := k d w356
  let w1715 := k b w1710
  let w1721 := k a w1715
  let w1744 := k c w1715
  let w1881 := k a w1690
  have z1_6 : (k a w6) = e := (Eq.trans (sym a w6) (rep_l a b))
  have z3_57 : (k c w57) = e := (Eq.trans (Eq.trans (sym c w57) (Eq.symm (congr (Eq.trans (congr (sym w6 c) (Eq.refl a)) (sym w21 a)) (Eq.refl c)))) (mid w6 a c (Eq.trans (sym w6 a) z1_6)))
  have z11_57 : (k w11 w57) = w355 := (Eq.trans (Eq.trans (rotate c d w57 z3_57) (congr (sym w57 d) (Eq.refl c))) (sym w187 c))
  have z1_57 : (k a w57) = e := (Eq.trans (sym a w57) (rep_l a w21))
  have z38_57 : (k w38 w57) = w356 := (Eq.trans (Eq.trans (nest a w11 w21) (congr (sym w38 w21) (Eq.refl a))) (sym w316 a))
  have z1_355 : (k a w355) = w356 := (Eq.trans (Eq.trans (sym a w355) (Eq.symm (Eq.trans (rotate a w11 w57 z1_57) (congr (Eq.trans (sym w57 w11) z11_57) (Eq.refl a))))) z38_57)
  have z1_356 : (k a w356) = e := (Eq.trans (sym a w356) (rep_l a w316))
  have z1_10 : (k a w10) = e := (Eq.trans (sym a w10) (rep_l a c))
  have z6_10 : (k w6 w10) = w57 := (Eq.trans (Eq.trans (nest a b c) (congr (sym w6 c) (Eq.refl a))) (sym w21 a))
  have z1_28 : (k a w28) = w57 := (Eq.trans (Eq.trans (sym a w28) (Eq.symm (Eq.trans (rotate a b w10 z1_10) (congr (sym w10 b) (Eq.refl a))))) z6_10)
  have z3_11 : (k c w11) = e := (Eq.trans (sym c w11) (rep_l c d))
  have z10_38 : (k w10 w38) = e := (Eq.trans (Eq.symm (congr (sym c a) (sym w11 a))) (fork c w11 a z3_11))
  have z28_38 : (k w28 w38) = w354 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w38 b) (Eq.refl w10))) (rotate w38 b w10 (Eq.trans (sym w38 w10) z10_38))) (congr (sym w10 b) (Eq.refl w38)))) (sym w203 w10))
  have z1_354 : (k a w354) = w356 := (Eq.trans (Eq.trans (sym a w354) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (Eq.refl (k a w11)) z1_28)) (nest a w11 w28)) (congr (Eq.trans (sym w38 w28) z28_38) (Eq.refl a))))) z38_57)
  have z1_38 : (k a w38) = e := (Eq.trans (sym a w38) (rep_l a w11))
  have z2_356 : (k b w356) = e := (Eq.trans (Eq.trans (sym b w356) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (sym w38 b) (Eq.refl w10)) (sym w203 w10)) (Eq.refl a)) (Eq.trans (sym w354 a) z1_354)) (Eq.refl b)))) (star w38 w10 a b (Eq.trans (sym w38 w10) z10_38) (Eq.trans (sym w38 a) z1_38) (Eq.trans (sym w10 a) z1_10)).1)
  have z3_356 : (k c w356) = e := (Eq.trans (Eq.trans (sym c w356) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.refl (k a w11)) (sym w6 c)) (sym w38 w21)) (Eq.refl a)) (sym w316 a)) (Eq.refl c)))) (matching_b a w6 w11 c z1_6 (Eq.trans (sym w11 c) z3_11)))
  have z4_355 : (k d w355) = e := (Eq.trans (Eq.trans (sym d w355) (Eq.symm (congr (Eq.trans (congr (sym w57 d) (Eq.refl c)) (sym w187 c)) (Eq.refl d)))) (mid w57 c d (Eq.trans (sym w57 c) z3_57)))
  have z1_1710 : (k a w1710) = e := (Eq.trans (Eq.trans (sym a w1710) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w355 a) z1_355) (Eq.refl d)) (sym w356 d)) (Eq.refl a)))) (mid w355 d a (Eq.trans (sym w355 d) z4_355)))
  have z1_1721 : (k a w1721) = e := (Eq.trans (sym a w1721) (rep_l a w1715))
  have z2_1721 : (k b w1721) = e := (Eq.trans (Eq.trans (sym b w1721) (Eq.symm (congr (Eq.trans (congr (sym w1710 b) (Eq.refl a)) (sym w1715 a)) (Eq.refl b)))) (mid w1710 a b (Eq.trans (sym w1710 a) z1_1710)))
  have z6_21 : (k w6 w21) = e := (Eq.trans (Eq.trans (sym w6 w21) (Eq.symm (congr (sym w6 c) (Eq.refl w6)))) (rep_l w6 c))
  have z6_356 : (k w6 w356) = e := (Eq.trans (Eq.trans (sym w6 w356) (Eq.symm (congr (Eq.trans (congr (sym w38 w21) (Eq.refl a)) (sym w316 a)) (Eq.refl w6)))) (path_middle a w6 w38 w21 z1_6 z1_38 z6_21))
  have z6_1710 : (k w6 w1710) = w1721 := (Eq.trans (Eq.trans (rotate a b w1710 z1_1710) (congr (sym w1710 b) (Eq.refl a))) (sym w1715 a))
  have z22_356 : (k w22 w356) = w1721 := (Eq.trans (Eq.trans (Eq.trans (Eq.symm (congr (sym w6 d) (Eq.refl w356))) (rotate w6 d w356 z6_356)) (congr (sym w356 d) (Eq.refl w6))) (Eq.trans (sym w1710 w6) z6_1710))
  have z6_57 : (k w6 w57) = e := (Eq.trans (sym w6 w57) (both z1_6 (Eq.trans (sym w21 w6) z6_21)))
  have z22_187 : (k w22 w187) = e := (Eq.trans (Eq.symm (congr (sym w6 d) (sym w57 d))) (fork w6 w57 d z6_57))
  have z48_355 : (k w48 w355) = e := (Eq.trans (Eq.symm (congr (sym w22 c) (sym w187 c))) (fork w22 w187 c z22_187))
  have z6_22 : (k w6 w22) = e := (Eq.trans (Eq.trans (sym w6 w22) (Eq.symm (congr (sym w6 d) (Eq.refl w6)))) (rep_l w6 d))
  have z21_48 : (k w21 w48) = e := (Eq.trans (Eq.symm (congr (sym w6 c) (sym w22 c))) (fork w6 w22 c z6_22))
  have z49_57 : (k w49 w57) = e := (Eq.trans (Eq.trans (sym w49 w57) (Eq.symm (congr (sym w21 a) (sym w48 a)))) (fork w21 w48 a z21_48))
  have z4_22 : (k d w22) = e := (Eq.trans (sym d w22) (rep_l d w6))
  have z11_48 : (k w11 w48) = e := (Eq.trans (Eq.symm (congr (sym d c) (sym w22 c))) (fork d w22 c z4_22))
  have z1_743 : (k a w743) = e := (Eq.trans (Eq.trans (sym a w743) (Eq.symm (congr (Eq.trans (congr (sym w48 a) (Eq.refl w11)) (sym w49 w11)) (Eq.refl a)))) (mid w48 w11 a (Eq.trans (sym w48 w11) z11_48)))
  have z57_743 : (k w57 w743) = w1881 := (Eq.trans (Eq.symm (Eq.trans (Eq.symm (congr (sym w743 w21) (Eq.refl a))) (rotate w743 w21 a (Eq.trans (sym w743 a) z1_743)))) (sym w1690 a))
  have z49_355 : (k w49 w355) = w1881 := (Eq.trans (Eq.trans (sym w49 w355) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w49 w11) (Eq.refl w57))) (rotate w49 w11 w57 z49_57)) (congr (Eq.trans (sym w57 w11) z11_57) (Eq.refl w49))))) (Eq.trans (sym w743 w57) z57_743))
  have z48_356 : (k w48 w356) = w1881 := (Eq.trans (Eq.trans (sym w48 w356) (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w48 a) (Eq.refl w355))) (rotate w48 a w355 z48_355)) (congr (Eq.trans (sym w355 a) z1_355) (Eq.refl w48))))) z49_355)
  have z3_1721 : (k c w1721) = w1881 := (Eq.trans (Eq.trans (sym c w1721) (Eq.symm (Eq.trans (rotate c w22 w356 z3_356) (congr (Eq.trans (sym w356 w22) z22_356) (Eq.refl c))))) z48_356)
  have z4_1721 : (k d w1721) = e := (Eq.trans (Eq.trans (sym d w1721) (Eq.symm (congr (Eq.trans (congr (sym w356 d) (Eq.refl w6)) (Eq.trans (sym w1710 w6) z6_1710)) (Eq.refl d)))) (mid w356 w6 d (Eq.trans (sym w356 w6) z6_356)))
  have b0120320310 : H w1721 := cov w1721 (lift_eq (Eq.symm (Eq.trans (sym w1721 a) z1_1721)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1721 b) z2_1721)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1721 c) z3_1721)) (lift_eq (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 c) (Eq.refl a)) (sym w21 a)) (Eq.refl d)) (sym w57 d)) (Eq.refl c)) (sym w187 c)) (Eq.refl a)) (Eq.trans (sym w355 a) z1_355)) (Eq.refl d)) (sym w356 d)) (Eq.refl b)) (sym w1710 b)) (Eq.refl a)) (sym w1715 a)) (Eq.refl c)) (Eq.trans (sym w1721 c) z3_1721)) (lift_eq (Eq.symm (special_tail a b c d)) hz))) (lift_eq (Eq.symm (Eq.trans (sym w1721 d) z4_1721)) hz)
  have z2_1715 : (k b w1715) = e := (Eq.trans (sym b w1715) (rep_l b w1710))
  have z9_356 : (k w9 w356) = e := (both z2_356 z3_356)
  have z3_1710 : (k c w1710) = e := (Eq.trans (Eq.trans (sym c w1710) (Eq.symm (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w57 d) (Eq.refl c)) (sym w187 c)) (Eq.refl a)) (Eq.trans (sym w355 a) z1_355)) (Eq.refl d)) (sym w356 d)) (Eq.refl c)))) (adjacent_a w57 c a d (Eq.trans (sym w57 c) z3_57) (Eq.trans (sym w57 a) z1_57)))
  have z9_1710 : (k w9 w1710) = w1744 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w1710 b) (Eq.refl c))) (rotate w1710 b c (Eq.trans (sym w1710 c) z3_1710))) (congr (sym c b) (Eq.refl w1710)))) (sym w1715 c))
  have z18_356 : (k w18 w356) = w1744 := (Eq.trans (Eq.symm (Eq.trans (Eq.trans (Eq.symm (congr (sym w356 d) (Eq.refl w9))) (rotate w356 d w9 (Eq.trans (sym w356 w9) z9_356))) (congr (sym w9 d) (Eq.refl w356)))) (Eq.trans (sym w1710 w9) z9_1710))
  have z2_57 : (k b w57) = e := (Eq.trans (Eq.trans (sym b w57) (Eq.symm (congr (Eq.trans (congr (sym w6 c) (Eq.refl a)) (sym w21 a)) (Eq.refl b)))) (top_pair a b c))
  have z9_355 : (k w9 w355) = e := (Eq.trans (Eq.symm (congr (sym c b) (Eq.trans (sym w57 w11) z11_57))) (path c w57 w11 b z3_57 z3_11 (Eq.trans (sym w57 b) z2_57)))
  have z18_355 : (k w18 w355) = e := (both z4_355 z9_355)
  have z1_1744 : (k a w1744) = e := (Eq.trans (Eq.trans (sym a w1744) (Eq.symm (congr (Eq.trans (congr (Eq.trans (sym w355 a) z1_355) (Eq.refl w18)) (Eq.trans (sym w356 w18) z18_356)) (Eq.refl a)))) (mid w355 w18 a (Eq.trans (sym w355 w18) z18_355)))
  have z2_1744 : (k b w1744) = e := (Eq.trans (Eq.trans (sym b w1744) (Eq.symm (congr (Eq.trans (congr (sym w1710 b) (Eq.refl c)) (sym w1715 c)) (Eq.refl b)))) (mid w1710 c b (Eq.trans (sym w1710 c) z3_1710)))
  have z3_1744 : (k c w1744) = e := (Eq.trans (sym c w1744) (rep_l c w1715))
  have z4_1744 : (k d w1744) = e := (Eq.trans (Eq.trans (sym d w1744) (Eq.symm (congr (Eq.trans (congr (sym w356 d) (Eq.refl w9)) (Eq.trans (sym w1710 w9) z9_1710)) (Eq.refl d)))) (mid w356 w9 d (Eq.trans (sym w356 w9) z9_356)))
  have b0120320312 : H w1744 := cov w1744 (lift_eq (Eq.symm (Eq.trans (sym w1744 a) z1_1744)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1744 b) z2_1744)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1744 c) z3_1744)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1744 d) z4_1744)) hz)
  have z4_1715 : (k d w1715) = e := (Eq.trans (Eq.trans (sym d w1715) (Eq.symm (congr (Eq.trans (congr (sym w356 d) (Eq.refl b)) (sym w1710 b)) (Eq.refl d)))) (mid w356 b d (Eq.trans (sym w356 b) z2_356)))
  have b012032031 : H w1715 := cov w1715 (lift_eq (Eq.symm (sym w1715 a)) b0120320310) (lift_eq (Eq.symm (Eq.trans (sym w1715 b) z2_1715)) hz) (lift_eq (Eq.symm (sym w1715 c)) b0120320312) (lift_eq (Eq.symm (Eq.trans (sym w1715 d) z4_1715)) hz)
  have z4_1710 : (k d w1710) = e := (Eq.trans (sym d w1710) (rep_l d w356))
  have b01203203 : H w1710 := cov w1710 (lift_eq (Eq.symm (Eq.trans (sym w1710 a) z1_1710)) hz) (lift_eq (Eq.symm (sym w1710 b)) b012032031) (lift_eq (Eq.symm (Eq.trans (sym w1710 c) z3_1710)) hz) (lift_eq (Eq.symm (Eq.trans (sym w1710 d) z4_1710)) hz)
  have b0120320 : H w356 := cov w356 (lift_eq (Eq.symm (Eq.trans (sym w356 a) z1_356)) hz) (lift_eq (Eq.symm (Eq.trans (sym w356 b) z2_356)) hz) (lift_eq (Eq.symm (Eq.trans (sym w356 c) z3_356)) hz) (lift_eq (Eq.symm (sym w356 d)) b01203203)
  exact (lift_eq (Eq.symm (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (Eq.trans (congr (sym w6 c) (Eq.refl a)) (sym w21 a)) (Eq.refl d)) (sym w57 d)) (Eq.refl c)) (sym w187 c)) (Eq.refl a)) (Eq.trans (sym w355 a) z1_355))) b0120320)

end UniversalInvolutionGroup.ColourDescent.Atom
