import VerifyBinary
import VerifySource
import Alphabet

/-!
Complete avoidance of ABCDADC.CDADCBA by the binary coding of b₅.
The two checked finite families concern arbitrary nonempty substitutions,
including occurrences that overlap and arbitrarily long images.
-/

namespace FormulaAvoidability

open B5 B5.Marked

theorem firstCandidate_avoids : Avoids firstCandidate.limit :=
  avoided_of_test (Checked.all (test:=sourceTest) (size:=2873) source_checked)
    (allInitial binary_checked)

theorem binary_formula_avoidable : BinaryAvoidable :=
  ⟨firstCandidate.limit,firstCandidate_avoids⟩

/-- Theorem 25(2) and the preceding question of Ochem and Rosenfeld.
The least alphabet size is exactly two. -/
theorem ochem_rosenfeld_index_two (k : Nat) :
    (∃ w : InfiniteWord (Fin k), Avoids w) ↔ 2 ≤ k :=
  index_two_of_binary binary_formula_avoidable k

#print axioms firstCandidate_avoids
#print axioms binary_formula_avoidable
#print axioms ochem_rosenfeld_index_two

end FormulaAvoidability
