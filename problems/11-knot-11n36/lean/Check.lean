import VisibleCut
import Alexander
import Ribbon
import CapOrder
import LiftFiltration

example : VisibleCut.crossCount VisibleCut.mutatedTangle VisibleCut.edges = 4 :=
  VisibleCut.originalCut
example (s : Bool) : VisibleCut.crossCount
    (fun v => if v = 11 then s else VisibleCut.mutatedTangle v) VisibleCut.bandEdges = 6 :=
  VisibleCut.cutAfterBand s
example : ∀ n : Nat, n*n ≠ 201 := VisibleCut.detProductNotSquare

#print axioms VisibleCut.originalCut
#print axioms VisibleCut.cutAfterBand
#print axioms VisibleCut.detProductNotSquare


example : Alexander.laplace Alexander.minor 13 (List.range 13) =
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0] := Alexander.determinantCoefficients

#print axioms Alexander.determinantCoefficients

example : ∀ i : Fin 30, Ribbon.remainder 313 (i.val+2) ≠ 0 := Ribbon.smallDivisorCheck
#print axioms Ribbon.smallDivisorCheck

example (d q t : Nat) (hq : 0 < q) (hqd : q ∣ d)
    (h : d*d = t*q) (ht : t ∣ 67) : d = 1 ∨ d = 67 :=
  CapOrder.divisors67 d (CapOrder.doubleTargetDividesSource d q t 67 hq hqd h ht)
#print axioms CapOrder.doubleTargetDividesSource
#print axioms CapOrder.divisors67

example : LiftFiltration.imageDimension 0 = 0 ∧ LiftFiltration.imageDimension 1 = 1 :=
  LiftFiltration.firstNonzeroBetweenCuts
#print axioms LiftFiltration.squareZero
#print axioms LiftFiltration.filtered
#print axioms LiftFiltration.total
#print axioms LiftFiltration.firstNonzeroBetweenCuts
