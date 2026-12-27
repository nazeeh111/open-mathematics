import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_86_0 : Checked (smallInitial 86 1 3 274) 0 1 := partExact 86 1 3 274 0 (by decide +kernel)
private theorem part_86_1 : Checked (smallInitial 86 1 3 274) 1 1 := partExact 86 1 3 274 1 (by decide +kernel)
private theorem part_86_2 : Checked (smallInitial 86 1 3 274) 2 1 := partExact 86 1 3 274 2 (by decide +kernel)
private theorem check86 : Checked flatInitial 86 1 :=
  mergeInitial (x:=86) (depth:=1) (count:=3) (salt:=274) (by decide)
    (joinExact (smallInitial 86 1 3 274) 0 1 1 2 3 rfl rfl
    part_86_0
    (joinExact (smallInitial 86 1 3 274) 1 1 2 1 2 rfl rfl
    part_86_1
    part_86_2))
private theorem check87 : Checked flatInitial 87 1 := startExact 87 (by decide +kernel)

theorem Binary0086 : Checked flatInitial 86 2 :=
  (joinExact flatInitial 86 1 87 1 2 rfl rfl
    check86
    check87)

#print axioms Binary0086

end FormulaAvoidability.B5.Marked
