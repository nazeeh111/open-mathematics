import Exact

namespace Tangrams.Audit
/-- Acceptance against the infinite-word definition over each alphabet size. -/
theorem five_cut_alphabet :
    (∃ word : Nat → Fin 5, InfiniteAvoids word 5) ∧
    (∀ q : Nat, q < 5 → ¬ ∃ word : Nat → Fin q, InfiniteAvoids word 5) := by
  obtain ⟨upper, lower⟩ := five_is_least
  refine ⟨upper, ?_⟩
  intro q small possible
  have := lower q possible
  omega

#print axioms five_cut_alphabet
end Tangrams.Audit
