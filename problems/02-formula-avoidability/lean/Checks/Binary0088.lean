import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_88_0 : Checked (smallInitial 88 1 7 445) 0 1 := partExact 88 1 7 445 0 (by decide +kernel)
private theorem part_88_1 : Checked (smallInitial 88 1 7 445) 1 1 := partExact 88 1 7 445 1 (by decide +kernel)
private theorem part_88_2 : Checked (smallInitial 88 1 7 445) 2 1 := partExact 88 1 7 445 2 (by decide +kernel)
private theorem part_88_3 : Checked (smallInitial 88 1 7 445) 3 1 := partExact 88 1 7 445 3 (by decide +kernel)
private theorem part_88_4 : Checked (smallInitial 88 1 7 445) 4 1 := partExact 88 1 7 445 4 (by decide +kernel)
private theorem part_88_5 : Checked (smallInitial 88 1 7 445) 5 1 := partExact 88 1 7 445 5 (by decide +kernel)
private theorem part_88_6 : Checked (smallInitial 88 1 7 445) 6 1 := partExact 88 1 7 445 6 (by decide +kernel)
private theorem check88 : Checked flatInitial 88 1 :=
  mergeInitial (x:=88) (depth:=1) (count:=7) (salt:=445) (by decide)
    (joinExact (smallInitial 88 1 7 445) 0 3 3 4 7 rfl rfl
    (joinExact (smallInitial 88 1 7 445) 0 1 1 2 3 rfl rfl
    part_88_0
    (joinExact (smallInitial 88 1 7 445) 1 1 2 1 2 rfl rfl
    part_88_1
    part_88_2))
    (joinExact (smallInitial 88 1 7 445) 3 2 5 2 4 rfl rfl
    (joinExact (smallInitial 88 1 7 445) 3 1 4 1 2 rfl rfl
    part_88_3
    part_88_4)
    (joinExact (smallInitial 88 1 7 445) 5 1 6 1 2 rfl rfl
    part_88_5
    part_88_6)))
private theorem check89 : Checked flatInitial 89 1 := startExact 89 (by decide +kernel)

theorem Binary0088 : Checked flatInitial 88 2 :=
  (joinExact flatInitial 88 1 89 1 2 rfl rfl
    check88
    check89)

#print axioms Binary0088

end FormulaAvoidability.B5.Marked
