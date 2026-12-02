import NAEPotential

open DecisionTreeLearning.NAEPotential

-- The central corner stays at p, where the potential is zero.
example : outputNinths .center .center .center = 6 := by decide
example : outputPotential30 .center .center .center = 0 := by decide

-- With one zero and two central coordinates, F = 8/9 and both
-- sides of the proposed bound are positive and equal.
example : outputNinths .zero .center .center = 8 := by decide
example : outputPotential30 .zero .center .center = 20 := by decide
example : inputPotential30 .zero .center .center = 42 := by decide

example : 21 * outputPotential30 .zero .center .center =
    10 * inputPotential30 .zero .center .center :=
  (cornerEquality .zero .center .center).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

-- The same formerly tight corner becomes strict at the smaller factor.
example : 41 * outputPotential30 .zero .center .center <
    20 * inputPotential30 .zero .center .center :=
  cornerStrict .zero .center .center (by decide)

-- This corner lies below p, so the other potential branch is exercised.
example : outputPotential30 .one .one .one = 42 := by decide

example : 21 * outputPotential30 .one .one .one ≤
    10 * inputPotential30 .one .one .one :=
  cornerBound .one .one .one

#print axioms DecisionTreeLearning.NAEPotential.cornerBound
#print axioms DecisionTreeLearning.NAEPotential.cornerStrict
#print axioms DecisionTreeLearning.NAEPotential.cornerEquality
