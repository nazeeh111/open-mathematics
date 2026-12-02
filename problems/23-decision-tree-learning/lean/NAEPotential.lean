import Lean

namespace DecisionTreeLearning.NAEPotential

/-- A corner coordinate is zero, `p = 2/3`, or one. -/
inductive Corner where
  | zero
  | center
  | one
  deriving DecidableEq

/-- Three times the corner coordinate. -/
def Corner.thirds : Corner → Int
  | .zero => 0
  | .center => 2
  | .one => 3

/-- Nine times `F(x,y,z) = x+y+z-xy-xz-yz` at the supplied corners. -/
def outputNinths (x y z : Corner) : Int :=
  let a := x.thirds
  let b := y.thirds
  let c := z.thirds
  3 * (a + b + c) - a * b - a * c - b * c

/-- Thirty times the potential at a coordinate given in ninths. Its two
branches implement `(7/5)(p-q)/p` and `(q-p)/(1-p)` at `p = 2/3`. -/
def potential30 (qNinths : Int) : Int :=
  if qNinths ≤ 6 then 7 * (6 - qNinths) else 10 * (qNinths - 6)

def inputPotential30 (x y z : Corner) : Int :=
  potential30 (3 * x.thirds) + potential30 (3 * y.thirds) + potential30 (3 * z.thirds)

def outputPotential30 (x y z : Corner) : Int :=
  potential30 (outputNinths x y z)

/-- The 27 corners satisfy the potential contraction at `lambda = 21/10`. -/
theorem cornerBound (x y z : Corner) :
    21 * outputPotential30 x y z ≤ 10 * inputPotential30 x y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- The central corner is fixed, and every other corner has positive
strict slack at `lambda = 41/20`. -/
theorem cornerStrict (x y z : Corner)
    (noncentral : ¬ (x = .center ∧ y = .center ∧ z = .center)) :
    41 * outputPotential30 x y z < 20 * inputPotential30 x y z := by
  cases x <;> cases y <;> cases z <;>
    first | decide | exact False.elim (noncentral ⟨rfl, rfl, rfl⟩)

/-- At `lambda = 21/10`, equality occurs at the center and at the
three permutations of one zero and two central coordinates. -/
theorem cornerEquality (x y z : Corner) :
    21 * outputPotential30 x y z = 10 * inputPotential30 x y z ↔
      (x = .center ∧ y = .center ∧ z = .center) ∨
      (x = .zero ∧ y = .center ∧ z = .center) ∨
      (x = .center ∧ y = .zero ∧ z = .center) ∨
      (x = .center ∧ y = .center ∧ z = .zero) := by
  cases x <;> cases y <;> cases z <;> decide

end DecisionTreeLearning.NAEPotential
