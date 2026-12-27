import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_65_0 : Checked (smallInitial 65 1 12 341) 0 1 := partExact 65 1 12 341 0 (by decide +kernel)
private theorem part_65_1 : Checked (smallInitial 65 1 12 341) 1 1 := partExact 65 1 12 341 1 (by decide +kernel)
private theorem part_65_2 : Checked (smallInitial 65 1 12 341) 2 1 := partExact 65 1 12 341 2 (by decide +kernel)
private theorem part_65_3 : Checked (smallInitial 65 1 12 341) 3 1 := partExact 65 1 12 341 3 (by decide +kernel)
private theorem part_65_4 : Checked (smallInitial 65 1 12 341) 4 1 := partExact 65 1 12 341 4 (by decide +kernel)
private theorem part_65_5 : Checked (smallInitial 65 1 12 341) 5 1 := partExact 65 1 12 341 5 (by decide +kernel)
private theorem part_65_6 : Checked (smallInitial 65 1 12 341) 6 1 := partExact 65 1 12 341 6 (by decide +kernel)
private theorem part_65_7 : Checked (smallInitial 65 1 12 341) 7 1 := partExact 65 1 12 341 7 (by decide +kernel)
private theorem part_65_8 : Checked (smallInitial 65 1 12 341) 8 1 := partExact 65 1 12 341 8 (by decide +kernel)
private theorem part_65_9 : Checked (smallInitial 65 1 12 341) 9 1 := partExact 65 1 12 341 9 (by decide +kernel)
private theorem part_65_10 : Checked (smallInitial 65 1 12 341) 10 1 := partExact 65 1 12 341 10 (by decide +kernel)
private theorem part_65_11 : Checked (smallInitial 65 1 12 341) 11 1 := partExact 65 1 12 341 11 (by decide +kernel)

theorem Binary0065 : Checked flatInitial 65 1 :=
  mergeInitial (x:=65) (depth:=1) (count:=12) (salt:=341) (by decide)
    (joinExact (smallInitial 65 1 12 341) 0 6 6 6 12 rfl rfl
    (joinExact (smallInitial 65 1 12 341) 0 3 3 3 6 rfl rfl
    (joinExact (smallInitial 65 1 12 341) 0 1 1 2 3 rfl rfl
    part_65_0
    (joinExact (smallInitial 65 1 12 341) 1 1 2 1 2 rfl rfl
    part_65_1
    part_65_2))
    (joinExact (smallInitial 65 1 12 341) 3 1 4 2 3 rfl rfl
    part_65_3
    (joinExact (smallInitial 65 1 12 341) 4 1 5 1 2 rfl rfl
    part_65_4
    part_65_5)))
    (joinExact (smallInitial 65 1 12 341) 6 3 9 3 6 rfl rfl
    (joinExact (smallInitial 65 1 12 341) 6 1 7 2 3 rfl rfl
    part_65_6
    (joinExact (smallInitial 65 1 12 341) 7 1 8 1 2 rfl rfl
    part_65_7
    part_65_8))
    (joinExact (smallInitial 65 1 12 341) 9 1 10 2 3 rfl rfl
    part_65_9
    (joinExact (smallInitial 65 1 12 341) 10 1 11 1 2 rfl rfl
    part_65_10
    part_65_11))))

#print axioms Binary0065

end FormulaAvoidability.B5.Marked
