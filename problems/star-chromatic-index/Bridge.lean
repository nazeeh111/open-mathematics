/-- After naming the bridge 0, two colors can avoid both endpoint palettes
when these have been aligned inside {1,2}. -/
theorem alignedRoom (x : Fin 6) (hx : x = 0 ∨ x = 1 ∨ x = 2) :
    x ≠ 3 ∧ x ≠ 4 := by
  rcases hx with rfl | rfl | rfl <;> decide

/-- An internal bridge with disjoint flank colors breaks every alternating word. -/
theorem bridgeBreak {C : Type} (a b c d : C)
    (h : a ≠ c ∨ b ≠ d) : ¬ (a = c ∧ b = d) := by
  rintro ⟨rfl, rfl⟩
  rcases h with h | h <;> exact h rfl

#print axioms alignedRoom
#print axioms bridgeBreak
