import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_75_0 : Checked (smallInitial 75 0 13 253) 0 1 := partExact 75 0 13 253 0 (by decide +kernel)
private theorem part_75_1 : Checked (smallInitial 75 0 13 253) 1 1 := partExact 75 0 13 253 1 (by decide +kernel)
private theorem part_75_2 : Checked (smallInitial 75 0 13 253) 2 1 := partExact 75 0 13 253 2 (by decide +kernel)
private theorem part_75_3 : Checked (smallInitial 75 0 13 253) 3 1 := partExact 75 0 13 253 3 (by decide +kernel)
private theorem part_75_4 : Checked (smallInitial 75 0 13 253) 4 1 := partExact 75 0 13 253 4 (by decide +kernel)
private theorem part_75_5 : Checked (smallInitial 75 0 13 253) 5 1 := partExact 75 0 13 253 5 (by decide +kernel)
private theorem part_75_6 : Checked (smallInitial 75 0 13 253) 6 1 := partExact 75 0 13 253 6 (by decide +kernel)
private theorem part_75_7 : Checked (smallInitial 75 0 13 253) 7 1 := partExact 75 0 13 253 7 (by decide +kernel)
private theorem part_75_8 : Checked (smallInitial 75 0 13 253) 8 1 := partExact 75 0 13 253 8 (by decide +kernel)
private theorem part_75_9 : Checked (smallInitial 75 0 13 253) 9 1 := partExact 75 0 13 253 9 (by decide +kernel)
private theorem part_75_10 : Checked (smallInitial 75 0 13 253) 10 1 := partExact 75 0 13 253 10 (by decide +kernel)
private theorem part_75_11 : Checked (smallInitial 75 0 13 253) 11 1 := partExact 75 0 13 253 11 (by decide +kernel)
private theorem part_75_12 : Checked (smallInitial 75 0 13 253) 12 1 := partExact 75 0 13 253 12 (by decide +kernel)
private theorem check75 : Checked flatInitial 75 1 :=
  mergeInitial (x:=75) (depth:=0) (count:=13) (salt:=253) (by decide)
    (joinExact (smallInitial 75 0 13 253) 0 6 6 7 13 rfl rfl
    (joinExact (smallInitial 75 0 13 253) 0 3 3 3 6 rfl rfl
    (joinExact (smallInitial 75 0 13 253) 0 1 1 2 3 rfl rfl
    part_75_0
    (joinExact (smallInitial 75 0 13 253) 1 1 2 1 2 rfl rfl
    part_75_1
    part_75_2))
    (joinExact (smallInitial 75 0 13 253) 3 1 4 2 3 rfl rfl
    part_75_3
    (joinExact (smallInitial 75 0 13 253) 4 1 5 1 2 rfl rfl
    part_75_4
    part_75_5)))
    (joinExact (smallInitial 75 0 13 253) 6 3 9 4 7 rfl rfl
    (joinExact (smallInitial 75 0 13 253) 6 1 7 2 3 rfl rfl
    part_75_6
    (joinExact (smallInitial 75 0 13 253) 7 1 8 1 2 rfl rfl
    part_75_7
    part_75_8))
    (joinExact (smallInitial 75 0 13 253) 9 2 11 2 4 rfl rfl
    (joinExact (smallInitial 75 0 13 253) 9 1 10 1 2 rfl rfl
    part_75_9
    part_75_10)
    (joinExact (smallInitial 75 0 13 253) 11 1 12 1 2 rfl rfl
    part_75_11
    part_75_12))))
private theorem check76 : Checked flatInitial 76 1 := startExact 76 (by decide +kernel)
private theorem check77 : Checked flatInitial 77 1 := startExact 77 (by decide +kernel)
private theorem check78 : Checked flatInitial 78 1 := startExact 78 (by decide +kernel)
private theorem check79 : Checked flatInitial 79 1 := startExact 79 (by decide +kernel)

theorem Binary0075 : Checked flatInitial 75 5 :=
  (joinExact flatInitial 75 2 77 3 5 rfl rfl
    (joinExact flatInitial 75 1 76 1 2 rfl rfl
    check75
    check76)
    (joinExact flatInitial 77 1 78 2 3 rfl rfl
    check77
    (joinExact flatInitial 78 1 79 1 2 rfl rfl
    check78
    check79)))

#print axioms Binary0075

end FormulaAvoidability.B5.Marked
