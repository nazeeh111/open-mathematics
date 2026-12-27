import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check1152 : Checked sourceTest 1152 12 := by decide +kernel
private theorem check1164 : Checked sourceTest 1164 12 := by decide +kernel
private theorem check1176 : Checked sourceTest 1176 12 := by decide +kernel
private theorem check1188 : Checked sourceTest 1188 12 := by decide +kernel
private theorem check1200 : Checked sourceTest 1200 12 := by decide +kernel
private theorem check1212 : Checked sourceTest 1212 12 := by decide +kernel
private theorem check1224 : Checked sourceTest 1224 12 := by decide +kernel
private theorem check1236 : Checked sourceTest 1236 12 := by decide +kernel

theorem Source1152 : Checked sourceTest 1152 96 :=
  (Checked.join (Checked.join (Checked.join check1152
    check1164)
    (Checked.join check1176
    check1188))
    (Checked.join (Checked.join check1200
    check1212)
    (Checked.join check1224
    check1236)))

#print axioms Source1152

end FormulaAvoidability.B5.Marked
