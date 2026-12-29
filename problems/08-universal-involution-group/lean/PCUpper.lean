import PCProjection
import PCCertified
import Finiteness

/-!
Exact descent in the ordinary four-generator group. The equations
are applied to each central image of the discrepancies, and first
to successive powers of that image.
-/

namespace UniversalInvolutionGroup.PC.Certificate

open ColourDescent

variable {A : Type} {G : GroupLaws A} (f : U.Surjection G)

theorem onError_out (r : Nat) (h : size ≤ r) : onError f r = G.one := by
  rw [onError, if_neg (Nat.not_lt_of_le h)]

theorem onError_central (h : Projected f) (r : Nat) : G.Central (onError f r) := by
  rw [onError]
  split
  · exact h _
  · exact G.center_one

theorem onError_one (numbering : Numbering) (equations : PassRange checkAt 0 size)
    (h : Projected f) : ∀ r, onError f r = G.one := by
  obtain ⟨k,power⟩ := g4_binary_exponent
  have e (r : Nat) : G.iterateSquare k (onError f r) = G.one := by
    obtain ⟨x,eq⟩ := f.onto (onError f r)
    rw [← eq,← f.square_iter,power x]
    exact f.one
  refine G.reduce_exponent (onError_central f h) (onError_out f) ?_ k e
  intro m L unit
  have rules := indexed_rules f numbering h m L unit
  have all (i : Nat) (hi : i < size) : L.φ (expected i) = G.one :=
    answer_sound f rules (query i) (checkAt_spec (equations i (Nat.zero_le _) hi))
  intro r
  by_cases lt : r < size
  · exact rank_full L all r lt
  · rw [unit,onError_out f _ (by omega),G.iter_zero]

theorem projected_one (numbering : Numbering) (equations : PassRange checkAt 0 size)
    (h : Projected f) : ∀ a, f.π (discrepancy a) = G.one := by
  rintro ⟨j,i⟩
  by_cases ij : i < j
  · by_cases z : column j.val i.val = 0
    · exact projected_zero f numbering h ij z
    · rw [← indexed_discrepancy f numbering ij z]
      exact onError_one f numbering equations h _
  · simp only [discrepancy,ij,↓reduceIte,f.one]

theorem rules_exact (numbering : Numbering) (equations : PassRange checkAt 0 size)
    (j i : Ix) (ij : i < j) : U.comm (basis j) (basis i) = repr U basis (table.tail j i) := by
  have full := central_lift discrepancy g4_nilpotent
    (fun _ f h => projected_one f numbering equations h)
  rw [discrepancy_eq ij, full]
  exact U.mulOne _

set_option exponentiation.threshold 300 in
theorem cover_upper (numbering : Numbering) (equations : PassRange checkAt 0 size) :
    ∃ l : List G4, l.length = 2^268 ∧ ∀ x, x ∈ l :=
  upper_bound U table table_strict basis basis_sq (rules_exact numbering equations) basis_generates

#print axioms cover_upper

end UniversalInvolutionGroup.PC.Certificate
