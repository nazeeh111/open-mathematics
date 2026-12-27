import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check0 : Checked flatInitial 0 1 := by decide +kernel
private theorem check1 : Checked flatInitial 1 1 := by decide +kernel
private theorem check2 : Checked flatInitial 2 1 := by decide +kernel
private theorem check3 : Checked flatInitial 3 1 := by decide +kernel

theorem Binary0000 : Checked flatInitial 0 4 :=
  (Checked.join (Checked.join check0
    check1)
    (Checked.join check2
    check3))

#print axioms Binary0000

end FormulaAvoidability.B5.Marked
