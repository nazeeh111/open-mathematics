import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem sourceCheck0 : Checked sourceTest 0 3 := by decide +kernel
private theorem sourceCheck3 : Checked sourceTest 3 3 := by decide +kernel
private theorem sourceCheck6 : Checked sourceTest 6 3 := by decide +kernel
private theorem sourceCheck9 : Checked sourceTest 9 3 := by decide +kernel
private theorem sourceCheck12 : Checked sourceTest 12 3 := by decide +kernel
private theorem sourceCheck15 : Checked sourceTest 15 3 := by decide +kernel
private theorem sourceCheck18 : Checked sourceTest 18 3 := by decide +kernel
private theorem sourceCheck21 : Checked sourceTest 21 3 := by decide +kernel
private theorem sourceCheck24 : Checked sourceTest 24 3 := by decide +kernel
private theorem sourceCheck27 : Checked sourceTest 27 3 := by decide +kernel
private theorem sourceCheck30 : Checked sourceTest 30 3 := by decide +kernel
private theorem sourceCheck33 : Checked sourceTest 33 3 := by decide +kernel
private theorem sourceCheck36 : Checked sourceTest 36 3 := by decide +kernel
private theorem sourceCheck39 : Checked sourceTest 39 3 := by decide +kernel
private theorem sourceCheck42 : Checked sourceTest 42 3 := by decide +kernel
private theorem sourceCheck45 : Checked sourceTest 45 3 := by decide +kernel

theorem Source0000 : Checked sourceTest 0 48 :=
  (Checked.join (Checked.join (Checked.join (Checked.join sourceCheck0
    sourceCheck3)
    (Checked.join sourceCheck6
    sourceCheck9))
    (Checked.join (Checked.join sourceCheck12
    sourceCheck15)
    (Checked.join sourceCheck18
    sourceCheck21)))
    (Checked.join (Checked.join (Checked.join sourceCheck24
    sourceCheck27)
    (Checked.join sourceCheck30
    sourceCheck33))
    (Checked.join (Checked.join sourceCheck36
    sourceCheck39)
    (Checked.join sourceCheck42
    sourceCheck45))))

#print axioms Source0000

end FormulaAvoidability.B5.Marked
