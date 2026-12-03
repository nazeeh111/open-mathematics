import Std

/-! Checks the integer arithmetic for the lower certificate. The argument
linking Bernstein coefficients, quantile ranks and expected rewards is in
lower.md. -/

def denominator : Int := 3200
def cubic : Int := 9328

def scaledValue (slope intercept endpoint : Int) : Int :=
  cubic * endpoint ^ 3 + slope * endpoint * denominator ^ 2 +
    intercept * denominator ^ 3

def scaledDerivative (slope endpoint : Int) : Int :=
  3 * cubic * endpoint ^ 2 + slope * denominator ^ 2

-- The four coefficients are scaled by the same positive factor,
-- 3 * 10000 * denominator^3.
def bernsteinNonnegative (slope intercept left right : Int) : Prop :=
  let first := 3 * scaledValue slope intercept left
  let last := 3 * scaledValue slope intercept right
  let width := right - left
  0 ≤ first ∧
    0 ≤ first + width * scaledDerivative slope left ∧
    0 ≤ last - width * scaledDerivative slope right ∧
    0 ≤ last

instance (slope intercept left right : Int) :
    Decidable (bernsteinNonnegative slope intercept left right) := by
  unfold bernsteinNonnegative
  infer_instance

theorem lowerBernsteinCoefficients :
    ∀ i : Fin 32,
      let j : Int := Int.ofNat i.val
      bernsteinNonnegative 0 0 (32 * j) (32 * (j + 1)) ∧
      bernsteinNonnegative (-6300) 2016 (1024 + 31 * j) (1024 + 31 * (j + 1)) ∧
      bernsteinNonnegative (-16300) 8316 (2016 + 37 * j) (2016 + 37 * (j + 1)) := by
  decide

#print axioms lowerBernsteinCoefficients
