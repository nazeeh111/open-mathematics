import CommonFactor
open Golay GolaySelector FromGolay CommonFactor
example (n : Nat) (hn : n % 8 = 4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (d : Nat) (hd : d > 0) (f : Row) (unit : f 0 = 1) (monic : f d = 1)
    (bound : ∀ i, i > d → f i = 0)
    (a : dividesModTwo f (Urow n x y)) (b : dividesModTwo f (Vrow n x y))
    (c : dividesModTwo f (intReverse (n-1) (Urow n x y)))
    (e : dividesModTwo f (intReverse (n-1) (Vrow n x y))) : False :=
  noCommon hn x y hx hy hc f d hd unit monic bound ⟨a,b,c,e⟩
#print axioms CommonFactor.noCommon
