import Std

/-! Cross-multiplied rational evaluations used in the cycle selection and
    small-set arguments. No floating-point operations or native decisions. -/
namespace Quartic.Estimates

/-- M(c/d) > n for girth sixteen. -/
def moore (c d n : Nat) : Bool :=
  let a := c - d
  decide (n * d^7 < 2*(d^7 + a*d^6 + a^2*d^5 + a^3*d^4 +
                      a^4*d^3 + a^5*d^2 + a^6*d + a^7))

/-- N_r(c/d) > n. -/
def walks (c d r n : Nat) : Bool :=
  decide (n * d^r < c*(c-d)^(r-1))

/-- Removing at most L*z/2 vertices and leaving boundary at most L*z
    gives average degree greater than c/d at the specified breakpoint. -/
def after (n z L c d : Nat) : Bool :=
  decide (L*z < 2*n ∧ 2*L*z*d < (4*d-c)*(2*n-L*z))

theorem region :
    (moore 375 100 3736 && moore 388 100 5034 &&
    moore 3915 1000 5443 && moore 392 100 5504) = true := by decide

theorem initialDensity :
    3737^2 < 2^24 ∧ 34*12*100 < 12*3737 ∧
    5035^2 < 2^25 ∧ 34*25*1000 < 2*85*5035 ∧
    5444^2 < 2^25 ∧ 34*25*100 < 2*8*5444 := by decide

set_option exponentiation.threshold 320 in
theorem baseRows :
    5500^25 < 2^311 ∧
    after (25*5500) (34*311) 9 294 100 ∧
    after (2^13) (34*13) 9 335 100 ∧
    after (2^16) (34*16) 27 36 10 ∧
    after (2^20) (34*20) 27 396 100 := by decide

theorem baseWalks :
    (walks 294 100 13 (2^13) && walks 335 100 13 (2^16) &&
    walks 36 10 16 (2^20) && walks 396 100 16 (2^25)) = true := by decide

theorem levelEndpoints :
    1000 * 3^7 * (90*25-350) < 128 * 2^25 ∧
    (1000 * 3^8 * (90*136-350*5))^5 < (128*5)^5 * 2^136 ∧
    (1000 * 3^9 * (90*152-350*5))^5 < (128*5)^5 * 2^152 ∧
    1000 * (90*25-350) < 2^25 := by decide

theorem radiusFactors :
    (2 : Nat)^100 * 5^119 < 9^119 ∧
    3^5 < 2^8 ∧ 2^5*2^4 < 5^4 ∧
    100*129 < 936*16 := by decide

theorem largeSets :
    2^201 < (3736:Nat)^17 ∧
    68*81*1000 < 5500*56*18 ∧ 68*81*1000 < 2^25*56 ∧
    2000 < 232*9 ∧ 20000 < 232*90 := by decide

theorem largeMoore :
    (moore 384 100 4598 && moore 387 100 4922 &&
    moore 327 100 1108 && moore 349 100 1900 &&
    moore 37 10 3000) = true := by decide

theorem nearWalks :
    (walks 339 100 16 (2^19) && walks 392 100 16 (2^25) &&
    walks 308 100 13 (2^14) && walks 33 10 13 (2^16)) = true := by decide

theorem denseDegrees :
    56*100*(90*16-350) < 61*(2*2^16-27*(90*16-350)) ∧
    56*100*(90*19-350) < 8*(2*2^19-27*(90*19-350)) ∧
    2*10*(10*600+486) < 7*(2*2^14-9*(600+54)) ∧
    2*100*(10*268+486) < 92*(2*4922-9*(268+54)) := by decide

theorem smallMoore :
    (moore 344 100 1656 && moore 31 10 680 &&
    moore 3 1 418 && moore 29 10 375 &&
    moore 27 10 175 && moore 25 10 82 &&
    moore 23 10 42 && moore 22 10 29 &&
    moore 216 100 25 && moore 44 21 21) = true := by decide

end Quartic.Estimates
