import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check95 : Checked flatInitial 95 1 := by decide +kernel

theorem Binary0095 : Checked flatInitial 95 1 :=
  check95

#print axioms Binary0095

end FormulaAvoidability.B5.Marked
