import Std
namespace Adam.PivotExchange

-- The two Boolean coordinates say whether i and j are beaten by the pivot.
def cost (constant a b w : Int) : Bool → Bool → Int
  | false, false => constant
  | true, false => constant + a
  | false, true => constant + b
  | true, true => constant + a + b - w

theorem exchanged (constant a b w : Int) (positive : 0 < w)
    (safeRemove : cost constant a b w true false ≤ cost constant a b w false false)
    (safeAdd : cost constant a b w true false ≤ cost constant a b w true true) :
    cost constant a b w true true + w ≤ cost constant a b w false true ∧
    cost constant a b w false false + w ≤ cost constant a b w false true ∧
    cost constant a b w true true < cost constant a b w false true ∧
    cost constant a b w false false < cost constant a b w false true := by
  simp only [cost] at *
  omega

#print axioms exchanged
end Adam.PivotExchange
