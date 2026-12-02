import OrbitLearning

open DecisionTreeLearning.OrbitLearning

private def sample : List Nat := [0, 1, 2, 3]
private def odd (n : Nat) : Bool := n % 2 == 1

private def swapLow : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n => n

private def swapHigh : Nat → Nat
  | 2 => 3
  | 3 => 2
  | n => n

private def swapMiddle : Nat → Nat
  | 1 => 2
  | 2 => 1
  | n => n

private theorem lowPerm : List.Perm (sample.map swapLow) sample := by
  exact List.Perm.swap 0 1 [2, 3]

private theorem highPerm : List.Perm (sample.map swapHigh) sample := by
  exact (List.Perm.swap 2 3 []).cons 1 |>.cons 0

private theorem movesPreserve :
    ∀ g ∈ [swapLow, swapHigh], List.Perm (sample.map g) sample := by
  intro g member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact lowPerm
  · exact highPerm

-- These disjoint transpositions have two defects each and four in composition.
example : disagreementCount sample odd (fun x => odd (applyWord [swapLow, swapHigh] x)) =
    (disagreementCount sample odd (fun x => odd (swapLow x)) +
      disagreementCount sample odd (fun x => odd (swapHigh x))) := by decide

example : disagreementCount sample odd (fun x => odd (applyWord [swapLow, swapHigh] x)) ≤
    2 * 2 := by
  apply wordUniformDefectBound sample odd [swapLow, swapHigh] 2 movesPreserve
  intro g member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide

example : List.Perm (sample.map (applyWord [swapLow, swapHigh])) sample :=
  wordPreserves sample [swapLow, swapHigh] movesPreserve

-- Noncommuting moves are applied left to right.
example : applyWord [swapLow, swapMiddle] 0 = 2 := rfl
example : applyWord [swapMiddle, swapLow] 0 = 1 := rfl

#print axioms DecisionTreeLearning.OrbitLearning.disagreementPullback
#print axioms DecisionTreeLearning.OrbitLearning.wordPreserves
#print axioms DecisionTreeLearning.OrbitLearning.wordDefectBound
#print axioms DecisionTreeLearning.OrbitLearning.wordUniformDefectBound
