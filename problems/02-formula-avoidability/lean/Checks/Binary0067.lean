import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_67_0 : Checked (smallInitial 67 0 4 341) 0 1 := partExact 67 0 4 341 0 (by decide +kernel)
private theorem part_67_1 : Checked (smallInitial 67 0 4 341) 1 1 := partExact 67 0 4 341 1 (by decide +kernel)
private theorem part_67_2 : Checked (smallInitial 67 0 4 341) 2 1 := partExact 67 0 4 341 2 (by decide +kernel)
private theorem part_67_3 : Checked (smallInitial 67 0 4 341) 3 1 := partExact 67 0 4 341 3 (by decide +kernel)
private theorem check67 : Checked flatInitial 67 1 :=
  mergeInitial (x:=67) (depth:=0) (count:=4) (salt:=341) (by decide)
    (joinExact (smallInitial 67 0 4 341) 0 2 2 2 4 rfl rfl
    (joinExact (smallInitial 67 0 4 341) 0 1 1 1 2 rfl rfl
    part_67_0
    part_67_1)
    (joinExact (smallInitial 67 0 4 341) 2 1 3 1 2 rfl rfl
    part_67_2
    part_67_3))
private theorem check68 : Checked flatInitial 68 1 := startExact 68 (by decide +kernel)
private theorem check69 : Checked flatInitial 69 1 := startExact 69 (by decide +kernel)
private theorem check70 : Checked flatInitial 70 1 := startExact 70 (by decide +kernel)
private theorem check71 : Checked flatInitial 71 1 := startExact 71 (by decide +kernel)

theorem Binary0067 : Checked flatInitial 67 5 :=
  (joinExact flatInitial 67 2 69 3 5 rfl rfl
    (joinExact flatInitial 67 1 68 1 2 rfl rfl
    check67
    check68)
    (joinExact flatInitial 69 1 70 2 3 rfl rfl
    check69
    (joinExact flatInitial 70 1 71 1 2 rfl rfl
    check70
    check71)))

#print axioms Binary0067

end FormulaAvoidability.B5.Marked
