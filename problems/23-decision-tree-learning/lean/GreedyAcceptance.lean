import GreedyGate

open DecisionTreeLearning.GreedyGate

-- Width four and budget two require three data queries before a gate.
example : ¬ topEligible 2 2 (List.replicate (4 - 2) 3) := by decide
example : topEligible 2 6 (List.replicate (4 - 3) 11 ++ [0, 6]) := by decide
example : ¬ topEligible 2 6 (List.replicate (4 - 3) 11 ++ [7]) := by decide

private def lastGate : LayerExit 4 2 where
  taken := 3
  high := 11
  low := 2
  adjustment := 4
  otherScores := [0, 6]
  strict := by decide
  selected := by decide

private def fallback : LayerExit 4 2 where
  taken := 4
  high := 7
  low := 1
  adjustment := 3
  otherScores := [4]
  strict := by decide
  selected := by decide

-- Two of five layers escape prefix touches. A tied score stays eligible.
example : (5 - 3) * (4 - 2 + 1) ≤ 7 := by
  exact fallbackQueryLowerBound 5 3 4 2 7 (by decide) [lastGate, fallback]
    (by decide) (by decide)

-- Three depth-three leaves among sixteen assignments have combined mass 3/8.
example : ([3, 3, 3].map (fun d : Nat => 2 ^ (4 - d))).sum * 2 ^ 3 ≤ 3 * 2 ^ 4 := by
  exact fallbackMassBound 4 3 [3, 3, 3] (by decide) (by simp)

-- Two bad cells cover the ambient set, each with posterior one eighth.
example : 4 * (([(2, 16), (6, 48)] : List (Nat × Nat)).map Prod.fst).sum ≤ 32 := by
  apply antichainPosteriorBound 64 32
  · decide
  · decide
  · simp
