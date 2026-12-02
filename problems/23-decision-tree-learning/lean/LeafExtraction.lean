import Lean

namespace DecisionTreeLearning

private theorem scaledSumBound (xs : List Nat) (multiplier threshold : Nat)
    (bounded : ∀ x ∈ xs, multiplier * x ≤ threshold) :
    multiplier * xs.sum ≤ xs.length * threshold := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * threshold)]
    exact Nat.add_le_add (bounded x (by simp))
      (ih (fun y hy => bounded y (by simp [hy])))

private theorem existsLarge (xs : List Nat) (multiplier threshold : Nat)
    (positive : 0 < threshold) (count : xs.length ≤ multiplier)
    (total : threshold ≤ xs.sum) :
    ∃ x ∈ xs, threshold ≤ multiplier * x := by
  cases xs with
  | nil => simp at total; omega
  | cons x xs =>
    by_cases witness : ∃ y ∈ x :: xs, threshold ≤ multiplier * y
    · exact witness
    · exfalso
      have head : multiplier * x < threshold :=
        Nat.lt_of_not_ge (fun h => witness ⟨x, by simp, h⟩)
      have tail := scaledSumBound xs multiplier threshold
        (fun y hy => Nat.le_of_lt (Nat.lt_of_not_ge (fun h => witness ⟨y, by simp [hy], h⟩)))
      have strict : multiplier * (x :: xs).sum < (x :: xs).length * threshold := by
        simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
        rw [Nat.add_comm (xs.length * threshold)]
        exact Nat.add_lt_add_of_lt_of_le head tail
      have lower : (x :: xs).length * threshold ≤ multiplier * (x :: xs).sum :=
        Nat.mul_le_mul count total
      exact (Nat.not_lt_of_ge lower) strict

/-- A leaf's depth, scaled contribution, and scaled Fourier coefficient magnitudes. -/
structure LeafData where
  depth : Nat
  contribution : Nat
  magnitudes : List Nat

/-- Extract a leaf and a Fourier term with contribution and magnitude at least
`alpha / size`, and with `2 ^ depth ≤ scale * size / alpha`.
All conclusions are written without division. The input values
`alpha`, `contribution`, and every magnitude share denominator `scale`. -/
theorem extractLeafAndTerm (leaves : List LeafData) (alpha size scale : Nat)
    (positive : 0 < alpha) (sizeBound : leaves.length ≤ size)
    (correlation : alpha ≤ (leaves.map LeafData.contribution).sum)
    (massBound : ∀ leaf ∈ leaves, leaf.contribution * 2 ^ leaf.depth ≤ scale)
    (termCount : ∀ leaf ∈ leaves, leaf.magnitudes.length ≤ 2 ^ leaf.depth)
    (triangle : ∀ leaf ∈ leaves, leaf.contribution * 2 ^ leaf.depth ≤ leaf.magnitudes.sum) :
    ∃ leaf ∈ leaves, ∃ magnitude ∈ leaf.magnitudes,
      alpha ≤ size * leaf.contribution ∧
      alpha ≤ size * magnitude ∧
      alpha * 2 ^ leaf.depth ≤ size * scale := by
  have mappedSize : (leaves.map LeafData.contribution).length ≤ size := by
    simpa using sizeBound
  obtain ⟨contribution, hmem, hlarge⟩ :=
    existsLarge (leaves.map LeafData.contribution) size alpha positive mappedSize correlation
  obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hmem
  have productPositive : 0 < leaf.contribution * 2 ^ leaf.depth := by
    apply Nat.mul_pos _ (Nat.two_pow_pos _)
    apply Nat.pos_of_ne_zero
    intro hzero
    simp [hzero] at hlarge
    omega
  obtain ⟨magnitude, hterm, htermLarge⟩ :=
    existsLarge leaf.magnitudes (2 ^ leaf.depth) (leaf.contribution * 2 ^ leaf.depth)
      productPositive (termCount leaf hleaf) (triangle leaf hleaf)
  have termGe : leaf.contribution ≤ magnitude :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using htermLarge) (Nat.two_pow_pos _)
  refine ⟨leaf, hleaf, magnitude, hterm, hlarge, ?_, ?_⟩
  · exact Nat.le_trans hlarge (Nat.mul_le_mul_left size termGe)
  · calc
      alpha * 2 ^ leaf.depth ≤ (size * leaf.contribution) * 2 ^ leaf.depth :=
        Nat.mul_le_mul_right _ hlarge
      _ = size * (leaf.contribution * 2 ^ leaf.depth) := Nat.mul_assoc _ _ _
      _ ≤ size * scale := Nat.mul_le_mul_left size (massBound leaf hleaf)

end DecisionTreeLearning
