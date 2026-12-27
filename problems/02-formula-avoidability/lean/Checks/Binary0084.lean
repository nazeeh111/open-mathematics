import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_84_0 : Checked (smallInitial 84 1 5 359) 0 1 := partExact 84 1 5 359 0 (by decide +kernel)
private theorem part_84_1 : Checked (smallInitial 84 1 5 359) 1 1 := partExact 84 1 5 359 1 (by decide +kernel)
private theorem part_84_2 : Checked (smallInitial 84 1 5 359) 2 1 := partExact 84 1 5 359 2 (by decide +kernel)
private theorem part_84_3 : Checked (smallInitial 84 1 5 359) 3 1 := partExact 84 1 5 359 3 (by decide +kernel)
private theorem part_84_4 : Checked (smallInitial 84 1 5 359) 4 1 := partExact 84 1 5 359 4 (by decide +kernel)
private theorem check84 : Checked flatInitial 84 1 :=
  mergeInitial (x:=84) (depth:=1) (count:=5) (salt:=359) (by decide)
    (joinExact (smallInitial 84 1 5 359) 0 2 2 3 5 rfl rfl
    (joinExact (smallInitial 84 1 5 359) 0 1 1 1 2 rfl rfl
    part_84_0
    part_84_1)
    (joinExact (smallInitial 84 1 5 359) 2 1 3 2 3 rfl rfl
    part_84_2
    (joinExact (smallInitial 84 1 5 359) 3 1 4 1 2 rfl rfl
    part_84_3
    part_84_4)))
private theorem check85 : Checked flatInitial 85 1 := startExact 85 (by decide +kernel)

theorem Binary0084 : Checked flatInitial 84 2 :=
  (joinExact flatInitial 84 1 85 1 2 rfl rfl
    check84
    check85)

#print axioms Binary0084

end FormulaAvoidability.B5.Marked
