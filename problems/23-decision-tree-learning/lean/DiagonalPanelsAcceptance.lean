import DiagonalPanels

open DecisionTreeLearning.DiagonalPanels

example : 2 * 0 ≤ 2 ^ 0 := twiceLePowTwo 0
example : 2 * 2 ≤ 2 ^ 2 := twiceLePowTwo 2

-- A fixed selector with no data test contributes half its completions.
example : 2 ^ (2 - 2) * (2 * 4) ≤ 4 * 4 :=
  shallowError 2 2 0 0 4 4 (by decide) (by decide) (by decide)

-- When one of two possible selectors is resolved, the quarter bound is tight.
example : 2 ^ (2 - 1) * (2 * 2) ≤ 4 * 2 :=
  shallowError 2 1 1 1 2 2 (by decide) (by decide) (by decide)

example : (2 * 2 ^ 2) * 2 ^ (4 - 3) ≤ 2 ^ 4 :=
  deepLeafMass 4 2 3 (by decide) (by decide)

-- Three errors out of sixteen achieve the aggregate bound with two
-- deep leaves, each having two completions.
example : 8 * 16 ≤ 4 * (8 * 3) + 2 * 16 := by
  apply aggregateAddressError 8 16 2 3 [(8, 2), (4, 1)] [2, 2]
  · decide
  · simp
  · simp
  · decide
  · decide

#print axioms DecisionTreeLearning.DiagonalPanels.twiceLePowTwo
#print axioms DecisionTreeLearning.DiagonalPanels.shallowUnresolved
#print axioms DecisionTreeLearning.DiagonalPanels.shallowError
#print axioms DecisionTreeLearning.DiagonalPanels.deepLeafMass
#print axioms DecisionTreeLearning.DiagonalPanels.aggregateAddressError
