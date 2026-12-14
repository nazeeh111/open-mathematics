import SparseNames
import ThreeRowReduction

/-!
The reduction with literal occurrences supplied as a list of triples.
There is no upper bound on the variable names in the triples.
-/
namespace ThreeRows.Source

def compile (s : Input) := output (rename s)

theorem compile_iff (s : Input) : satisfiable s ↔ accepts (compile s) :=
  (rename_iff s).trans (explicit_reduction (rename s))

theorem quadratic (s : Input) :
    (compile s).size ≤ 6300 * (4*s.length+1)^2 ∧
    ∀ b ∈ compile s, b = 0 ∨ b = 1 := by
  refine ⟨?_,(explicit_size (rename s)).2⟩
  have e : 4*s.length = 3*s.length+s.length := by omega
  rw [e]
  exact quadratic_bits (rename s)

/-- A bounded numeric witness, checked solely against the output word. -/
theorem reduction (s : Input) :
    satisfiable s ↔ ∃ z, Witness.verify (compile s) z = true :=
  (compile_iff s).trans (Witness.verify_iff _)

end ThreeRows.Source
