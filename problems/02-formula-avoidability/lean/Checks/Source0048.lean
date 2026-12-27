import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem sourceCheck48 : Checked sourceTest 48 12 := by decide +kernel
private theorem sourceCheck60 : Checked sourceTest 60 12 := by decide +kernel
private theorem sourceCheck72 : Checked sourceTest 72 12 := by decide +kernel
private theorem sourceCheck84 : Checked sourceTest 84 12 := by decide +kernel

theorem Source0048 : Checked sourceTest 48 48 :=
  (Checked.join (Checked.join sourceCheck48
    sourceCheck60)
    (Checked.join sourceCheck72
    sourceCheck84))

#print axioms Source0048

end FormulaAvoidability.B5.Marked
