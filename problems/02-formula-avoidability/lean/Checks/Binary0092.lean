import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_92_0 : Checked (smallInitial 92 1 12 349) 0 1 := partExact 92 1 12 349 0 (by decide +kernel)
private theorem part_92_1 : Checked (smallInitial 92 1 12 349) 1 1 := partExact 92 1 12 349 1 (by decide +kernel)
private theorem part_92_2 : Checked (smallInitial 92 1 12 349) 2 1 := partExact 92 1 12 349 2 (by decide +kernel)
private theorem part_92_3 : Checked (smallInitial 92 1 12 349) 3 1 := partExact 92 1 12 349 3 (by decide +kernel)
private theorem part_92_4 : Checked (smallInitial 92 1 12 349) 4 1 := partExact 92 1 12 349 4 (by decide +kernel)
private theorem part_92_5 : Checked (smallInitial 92 1 12 349) 5 1 := partExact 92 1 12 349 5 (by decide +kernel)
private theorem part_92_6 : Checked (smallInitial 92 1 12 349) 6 1 := partExact 92 1 12 349 6 (by decide +kernel)
private theorem part_92_7 : Checked (smallInitial 92 1 12 349) 7 1 := partExact 92 1 12 349 7 (by decide +kernel)
private theorem part_92_8 : Checked (smallInitial 92 1 12 349) 8 1 := partExact 92 1 12 349 8 (by decide +kernel)
private theorem part_92_9 : Checked (smallInitial 92 1 12 349) 9 1 := partExact 92 1 12 349 9 (by decide +kernel)
private theorem part_92_10 : Checked (smallInitial 92 1 12 349) 10 1 := partExact 92 1 12 349 10 (by decide +kernel)
private theorem part_92_11 : Checked (smallInitial 92 1 12 349) 11 1 := partExact 92 1 12 349 11 (by decide +kernel)
private theorem check92 : Checked flatInitial 92 1 :=
  mergeInitial (x:=92) (depth:=1) (count:=12) (salt:=349) (by decide)
    (joinExact (smallInitial 92 1 12 349) 0 6 6 6 12 rfl rfl
    (joinExact (smallInitial 92 1 12 349) 0 3 3 3 6 rfl rfl
    (joinExact (smallInitial 92 1 12 349) 0 1 1 2 3 rfl rfl
    part_92_0
    (joinExact (smallInitial 92 1 12 349) 1 1 2 1 2 rfl rfl
    part_92_1
    part_92_2))
    (joinExact (smallInitial 92 1 12 349) 3 1 4 2 3 rfl rfl
    part_92_3
    (joinExact (smallInitial 92 1 12 349) 4 1 5 1 2 rfl rfl
    part_92_4
    part_92_5)))
    (joinExact (smallInitial 92 1 12 349) 6 3 9 3 6 rfl rfl
    (joinExact (smallInitial 92 1 12 349) 6 1 7 2 3 rfl rfl
    part_92_6
    (joinExact (smallInitial 92 1 12 349) 7 1 8 1 2 rfl rfl
    part_92_7
    part_92_8))
    (joinExact (smallInitial 92 1 12 349) 9 1 10 2 3 rfl rfl
    part_92_9
    (joinExact (smallInitial 92 1 12 349) 10 1 11 1 2 rfl rfl
    part_92_10
    part_92_11))))
private theorem check93 : Checked flatInitial 93 1 := startExact 93 (by decide +kernel)

theorem Binary0092 : Checked flatInitial 92 2 :=
  (joinExact flatInitial 92 1 93 1 2 rfl rfl
    check92
    check93)

#print axioms Binary0092

end FormulaAvoidability.B5.Marked
