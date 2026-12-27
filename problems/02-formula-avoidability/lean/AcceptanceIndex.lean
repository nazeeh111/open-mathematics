import IndexTwo

/-! Downstream checks that unfold the two fragments and alphabet quantifier. -/

open FormulaAvoidability

example :
    ∃ w : Nat → Fin 2, ∀ a b c d : List (Fin 2),
      a ≠ [] → b ≠ [] → c ≠ [] → d ≠ [] →
      Factor w (a ++ b ++ c ++ d ++ a ++ d ++ c) →
      ¬ Factor w (c ++ d ++ a ++ d ++ c ++ b ++ a) := by
  obtain ⟨w,h⟩ := binary_formula_avoidable
  exact ⟨w, fun a b c d na nb nc nd l r => h ⟨a,b,c,d,na,nb,nc,nd,l,r⟩⟩

example (k : Nat) :
    (∃ w : Nat → Fin k,
      ¬ ∃ a b c d : List (Fin k), a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
        (∃ i : Nat, ∀ j : Fin (a ++ b ++ c ++ d ++ a ++ d ++ c).length,
          w (i+j.val) = (a ++ b ++ c ++ d ++ a ++ d ++ c).get j) ∧
        (∃ i : Nat, ∀ j : Fin (c ++ d ++ a ++ d ++ c ++ b ++ a).length,
          w (i+j.val) = (c ++ d ++ a ++ d ++ c ++ b ++ a).get j)) ↔ 2 ≤ k :=
  ochem_rosenfeld_index_two k

example (w : Nat → Fin 1) :
    ∃ a b c d : List (Fin 1), a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
      Factor w (a ++ b ++ c ++ d ++ a ++ d ++ c) ∧
      Factor w (c ++ d ++ a ++ d ++ c ++ b ++ a) :=
  unary_unavoidable w

#print axioms FormulaAvoidability.ochem_rosenfeld_index_two
