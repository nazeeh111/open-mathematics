import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_73_0 : Checked (smallInitial 73 0 4 319) 0 1 := partExact 73 0 4 319 0 (by decide +kernel)
private theorem part_73_1 : Checked (smallInitial 73 0 4 319) 1 1 := partExact 73 0 4 319 1 (by decide +kernel)
private theorem part_73_2 : Checked (smallInitial 73 0 4 319) 2 1 := partExact 73 0 4 319 2 (by decide +kernel)
private theorem part_73_3 : Checked (smallInitial 73 0 4 319) 3 1 := partExact 73 0 4 319 3 (by decide +kernel)

theorem Binary0073 : Checked flatInitial 73 1 :=
  mergeInitial (x:=73) (depth:=0) (count:=4) (salt:=319) (by decide)
    (joinExact (smallInitial 73 0 4 319) 0 2 2 2 4 rfl rfl
    (joinExact (smallInitial 73 0 4 319) 0 1 1 1 2 rfl rfl
    part_73_0
    part_73_1)
    (joinExact (smallInitial 73 0 4 319) 2 1 3 1 2 rfl rfl
    part_73_2
    part_73_3))

#print axioms Binary0073

end FormulaAvoidability.B5.Marked
