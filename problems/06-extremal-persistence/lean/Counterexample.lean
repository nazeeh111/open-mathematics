import Certificate

namespace ExtremalPersistence

/-- An edge permutation in which all cross edges of a given partition come first. -/
def validPivotOrder (a b : Nat) (order : List Edge) : Prop :=
  (0 < a && 0 < b && order.length == (complete (a + b)).length &&
   order.eraseDups.length == order.length &&
   order.all ((complete (a + b)).contains ·) &&
   (order.take (a*b)).all (isCross a)) = true

set_option maxRecDepth 10000

theorem witness_valid : validPivotOrder 5 7 witness := by unfold validPivotOrder; decide
theorem balanced_valid : validPivotOrder 6 6 balanced := by unfold validPivotOrder; decide

/-- Failure of balanced dominance already on the bipartite-pivot subclass.
The score is the cycle-rank / component-product expression from the paper. -/
theorem counterexample :
    validPivotOrder 6 6 balanced ∧
    ¬ (∀ a b, a + b = 12 → ∀ order, validPivotOrder a b order →
        (trace a b order).sum ≤ (trace 6 6 balanced).sum) := by
  refine ⟨balanced_valid, ?_⟩
  intro dominates
  have bound := dominates 5 7 rfl witness witness_valid
  rw [witness_scores, balanced_scores] at bound
  exact (by decide : ¬ 520 ≤ 519) bound

#print axioms counterexample

end ExtremalPersistence
