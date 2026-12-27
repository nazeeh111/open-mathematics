import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check1056 : Checked sourceTest 1056 12 := by decide +kernel
private theorem check1068 : Checked sourceTest 1068 12 := by decide +kernel
private theorem check1080 : Checked sourceTest 1080 12 := by decide +kernel
private theorem check1092 : Checked sourceTest 1092 12 := by decide +kernel
private theorem check1104 : Checked sourceTest 1104 12 := by decide +kernel
private theorem check1116 : Checked sourceTest 1116 12 := by decide +kernel
private theorem check1128 : Checked sourceTest 1128 12 := by decide +kernel
private theorem check1140 : Checked sourceTest 1140 12 := by decide +kernel

theorem Source1056 : Checked sourceTest 1056 96 :=
  (Checked.join (Checked.join (Checked.join check1056
    check1068)
    (Checked.join check1080
    check1092))
    (Checked.join (Checked.join check1104
    check1116)
    (Checked.join check1128
    check1140)))

#print axioms Source1056

end FormulaAvoidability.B5.Marked
