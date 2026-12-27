import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_80_0 : Checked (smallInitial 80 1 3 296) 0 1 := partExact 80 1 3 296 0 (by decide +kernel)
private theorem part_80_1 : Checked (smallInitial 80 1 3 296) 1 1 := partExact 80 1 3 296 1 (by decide +kernel)
private theorem part_80_2 : Checked (smallInitial 80 1 3 296) 2 1 := partExact 80 1 3 296 2 (by decide +kernel)
private theorem check80 : Checked flatInitial 80 1 :=
  mergeInitial (x:=80) (depth:=1) (count:=3) (salt:=296) (by decide)
    (joinExact (smallInitial 80 1 3 296) 0 1 1 2 3 rfl rfl
    part_80_0
    (joinExact (smallInitial 80 1 3 296) 1 1 2 1 2 rfl rfl
    part_80_1
    part_80_2))
private theorem check81 : Checked flatInitial 81 1 := startExact 81 (by decide +kernel)

theorem Binary0080 : Checked flatInitial 80 2 :=
  (joinExact flatInitial 80 1 81 1 2 rfl rfl
    check80
    check81)

#print axioms Binary0080

end FormulaAvoidability.B5.Marked
