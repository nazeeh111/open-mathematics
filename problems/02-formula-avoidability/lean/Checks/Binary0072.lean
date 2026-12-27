import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_72_0 : Checked (smallInitial 72 1 14 429) 0 1 := partExact 72 1 14 429 0 (by decide +kernel)
private theorem part_72_1 : Checked (smallInitial 72 1 14 429) 1 1 := partExact 72 1 14 429 1 (by decide +kernel)
private theorem part_72_2 : Checked (smallInitial 72 1 14 429) 2 1 := partExact 72 1 14 429 2 (by decide +kernel)
private theorem part_72_3 : Checked (smallInitial 72 1 14 429) 3 1 := partExact 72 1 14 429 3 (by decide +kernel)
private theorem part_72_4 : Checked (smallInitial 72 1 14 429) 4 1 := partExact 72 1 14 429 4 (by decide +kernel)
private theorem part_72_5 : Checked (smallInitial 72 1 14 429) 5 1 := partExact 72 1 14 429 5 (by decide +kernel)
private theorem part_72_6 : Checked (smallInitial 72 1 14 429) 6 1 := partExact 72 1 14 429 6 (by decide +kernel)
private theorem part_72_7 : Checked (smallInitial 72 1 14 429) 7 1 := partExact 72 1 14 429 7 (by decide +kernel)
private theorem part_72_8 : Checked (smallInitial 72 1 14 429) 8 1 := partExact 72 1 14 429 8 (by decide +kernel)
private theorem part_72_9 : Checked (smallInitial 72 1 14 429) 9 1 := partExact 72 1 14 429 9 (by decide +kernel)
private theorem part_72_10 : Checked (smallInitial 72 1 14 429) 10 1 := partExact 72 1 14 429 10 (by decide +kernel)
private theorem part_72_11 : Checked (smallInitial 72 1 14 429) 11 1 := partExact 72 1 14 429 11 (by decide +kernel)
private theorem part_72_12 : Checked (smallInitial 72 1 14 429) 12 1 := partExact 72 1 14 429 12 (by decide +kernel)
private theorem part_72_13 : Checked (smallInitial 72 1 14 429) 13 1 := partExact 72 1 14 429 13 (by decide +kernel)

theorem Binary0072 : Checked flatInitial 72 1 :=
  mergeInitial (x:=72) (depth:=1) (count:=14) (salt:=429) (by decide)
    (joinExact (smallInitial 72 1 14 429) 0 7 7 7 14 rfl rfl
    (joinExact (smallInitial 72 1 14 429) 0 3 3 4 7 rfl rfl
    (joinExact (smallInitial 72 1 14 429) 0 1 1 2 3 rfl rfl
    part_72_0
    (joinExact (smallInitial 72 1 14 429) 1 1 2 1 2 rfl rfl
    part_72_1
    part_72_2))
    (joinExact (smallInitial 72 1 14 429) 3 2 5 2 4 rfl rfl
    (joinExact (smallInitial 72 1 14 429) 3 1 4 1 2 rfl rfl
    part_72_3
    part_72_4)
    (joinExact (smallInitial 72 1 14 429) 5 1 6 1 2 rfl rfl
    part_72_5
    part_72_6)))
    (joinExact (smallInitial 72 1 14 429) 7 3 10 4 7 rfl rfl
    (joinExact (smallInitial 72 1 14 429) 7 1 8 2 3 rfl rfl
    part_72_7
    (joinExact (smallInitial 72 1 14 429) 8 1 9 1 2 rfl rfl
    part_72_8
    part_72_9))
    (joinExact (smallInitial 72 1 14 429) 10 2 12 2 4 rfl rfl
    (joinExact (smallInitial 72 1 14 429) 10 1 11 1 2 rfl rfl
    part_72_10
    part_72_11)
    (joinExact (smallInitial 72 1 14 429) 12 1 13 1 2 rfl rfl
    part_72_12
    part_72_13))))

#print axioms Binary0072

end FormulaAvoidability.B5.Marked
