import MacroBudget

open DecisionTreeLearning.MacroBudget

private def firstRound : List Expansion :=
  [⟨3, [⟨1, 2⟩, ⟨2, 4⟩]⟩]

private def secondRound : List Expansion :=
  [⟨2, [⟨2, 4⟩]⟩, ⟨4, [⟨4, 8⟩]⟩]

private theorem twoRounds : Rounds 2 2 [3] [4, 8] := by
  apply Rounds.step (parents := firstRound) (j := 1)
  · simp [firstRound]
  · simp [firstRound]
  · apply Rounds.step (parents := secondRound) (j := 0)
    · simp [secondRound]
    · simp [secondRound]
    · exact Rounds.zero [4, 8]

-- Two rounds at factor two attain the budget upper bound.
example : (4 : Nat) + 8 ≤ 2 ^ 2 * 3 := iteratedBudget twoRounds

example : 2 ^ 2 * ([4, 8] : List Nat).length ≤ 2 ^ (2 * 2) * 3 := by
  exact activeMassHalves twoRounds (size := 3) (by decide) (by simp) 2 (by decide)

private def tightRound : List Expansion :=
  [⟨2, [⟨1, 1⟩, ⟨1, 1⟩]⟩]

private theorem tightSchedule : Rounds 1 1 [2] [1, 1] := by
  apply Rounds.step (parents := tightRound) (j := 0)
  · simp [tightRound]
  · simp [tightRound]
  · exact Rounds.zero [1, 1]

-- The two positive unit budgets pay for exactly two depth-one cells.
example : ([1, 1] : List Nat).length ≤ 1 ^ 1 * 2 :=
  activeCount tightSchedule (by decide) (by simp)

example : 2 ^ 1 * ([1, 1] : List Nat).length ≤ 2 ^ (1 * 1) * 2 :=
  activeMassHalves tightSchedule (by decide) (by simp) 1 (by decide)

-- Three charges of size five sum to 35/4 under the dyadic discount.
example : accumulatedCharge [5, 5, 5] = 70 := by decide

example : accumulatedCharge [5, 5, 5] ≤ 2 * 5 * 2 ^ 3 :=
  accumulatedChargeBound [5, 5, 5] 5 (by simp)

#print axioms DecisionTreeLearning.MacroBudget.roundBudget
#print axioms DecisionTreeLearning.MacroBudget.iteratedBudget
#print axioms DecisionTreeLearning.MacroBudget.activeCount
#print axioms DecisionTreeLearning.MacroBudget.activeMassHalves
#print axioms DecisionTreeLearning.MacroBudget.accumulatedChargeBound
