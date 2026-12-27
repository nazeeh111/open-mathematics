import MaskFilter

/-!
Use explicit endpoints for consecutive ranges. The two arithmetic
equalities below let Lean compare the endpoints as natural numbers
before any reduction of the finite predicates is required.
-/

namespace FormulaAvoidability.B5.Marked

theorem joinExact (test : Nat → Bool) (start left middle right total : Nat)
    (next : start + left = middle) (add : left + right = total)
    (h : Checked test start left) (k : Checked test middle right) :
    Checked test start total := by
  subst middle
  subst total
  exact h.join k

theorem partExact (x depth count salt i : Nat)
    (h : Checked (Filter.masked x depth count salt) i 1) :
    Checked (smallInitial x depth count salt) i 1 := by
  rwa [← Filter.masked_eq]

theorem startExact (i : Nat) (h : Checked Filter.start i 1) :
    Checked flatInitial i 1 := by
  rwa [← Filter.start_eq]

#print axioms joinExact
#print axioms partExact
#print axioms startExact

end FormulaAvoidability.B5.Marked
