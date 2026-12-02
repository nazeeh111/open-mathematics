import LeafExtraction

open DecisionTreeLearning

private def shallow : LeafData := ⟨1, 3, [1, 5]⟩
private def deep : LeafData := ⟨3, 1, [1, 1, 1, 1, 1, 1, 1, 1]⟩

-- At scale eight and total contribution four, depth three cannot be the witness.
example : ∃ leaf ∈ [shallow, deep], ∃ magnitude ∈ leaf.magnitudes,
    leaf.depth = 1 ∧ magnitude = 5 := by
  have result := extractLeafAndTerm [shallow, deep] 4 2 8
    (by decide) (by decide) (by decide)
    (by simp [shallow, deep])
    (by simp [shallow, deep])
    (by simp [shallow, deep])
  obtain ⟨leaf, hleaf, magnitude, hterm, _, hlarge, hdepth⟩ := result
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hleaf
  rcases hleaf with rfl | rfl
  · change magnitude ∈ [1, 5] at hterm
    change 4 ≤ 2 * magnitude at hlarge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
    have hmagnitude := hterm.resolve_left (by omega)
    exact ⟨shallow, by simp, magnitude, by simp [shallow, hmagnitude], rfl, hmagnitude⟩
  · change 4 * 2 ^ 3 ≤ 2 * 8 at hdepth
    omega

-- Both bounds can be equalities, including for a constant leaf at depth zero.
example : ∃ leaf ∈ ([⟨0, 1, [1]⟩] : List LeafData), ∃ magnitude ∈ leaf.magnitudes,
    1 ≤ 1 * leaf.contribution ∧ 1 ≤ 1 * magnitude ∧ 1 * 2 ^ leaf.depth ≤ 1 * 1 := by
  apply extractLeafAndTerm _ 1 1 1
  · decide
  · decide
  · decide
  all_goals simp

#print axioms DecisionTreeLearning.extractLeafAndTerm
