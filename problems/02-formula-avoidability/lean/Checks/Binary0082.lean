import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_82_0 : Checked (smallInitial 82 1 2 207) 0 1 := partExact 82 1 2 207 0 (by decide +kernel)
private theorem part_82_1 : Checked (smallInitial 82 1 2 207) 1 1 := partExact 82 1 2 207 1 (by decide +kernel)
private theorem check82 : Checked flatInitial 82 1 :=
  mergeInitial (x:=82) (depth:=1) (count:=2) (salt:=207) (by decide)
    (joinExact (smallInitial 82 1 2 207) 0 1 1 1 2 rfl rfl
    part_82_0
    part_82_1)
private theorem check83 : Checked flatInitial 83 1 := startExact 83 (by decide +kernel)

theorem Binary0082 : Checked flatInitial 82 2 :=
  (joinExact flatInitial 82 1 83 1 2 rfl rfl
    check82
    check83)

#print axioms Binary0082

end FormulaAvoidability.B5.Marked
