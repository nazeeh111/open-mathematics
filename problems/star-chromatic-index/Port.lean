/-- Two distinct parallel colors cannot both avoid five specified colors of Fin 6. -/
theorem portObstruction : ∀ a b : Fin 6,
    (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4) →
    (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4) → a = b := by decide

#print axioms portObstruction
