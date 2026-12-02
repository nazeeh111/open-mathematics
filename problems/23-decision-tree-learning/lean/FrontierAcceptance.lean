import Frontier

open DecisionTreeLearning FullBinaryTree

private def chain : FullBinaryTree :=
  branch leaf (branch leaf (branch leaf leaf))

-- At cap three the two shallow leaves cover four and two cells.
-- The remaining two cells are frontier nodes, although both are leaves.
example : dyadicSum (shallowExponents 3 chain) = 6 ∧ frontierCount 3 chain = 2 := by
  decide

example : binaryWeight (2 ^ 3 - frontierCount 3 chain) =
    (shallowExponents 3 chain).length := by
  change binaryWeight 6 = 2
  simp [binaryWeight]

-- Two copies of the same dyadic cell size carry into a single binary digit.
example : binaryWeight (dyadicSum [2, 2]) = 1 := by
  change binaryWeight 8 = 1
  simp [binaryWeight]

-- The cap-zero frontier consists of exactly the root.
example (tree : FullBinaryTree) : frontierCount 0 tree = 1 ∧ shallowExponents 0 tree = [] :=
  ⟨rfl, rfl⟩

#print axioms DecisionTreeLearning.frontierCoverage
#print axioms DecisionTreeLearning.frontierPopcountLowerBound
