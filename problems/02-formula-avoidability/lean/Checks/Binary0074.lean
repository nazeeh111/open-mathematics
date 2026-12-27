import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_74_0 : Checked (smallInitial 74 1 11 213) 0 1 := partExact 74 1 11 213 0 (by decide +kernel)
private theorem part_74_1 : Checked (smallInitial 74 1 11 213) 1 1 := partExact 74 1 11 213 1 (by decide +kernel)
private theorem part_74_2 : Checked (smallInitial 74 1 11 213) 2 1 := partExact 74 1 11 213 2 (by decide +kernel)
private theorem part_74_3 : Checked (smallInitial 74 1 11 213) 3 1 := partExact 74 1 11 213 3 (by decide +kernel)
private theorem part_74_4 : Checked (smallInitial 74 1 11 213) 4 1 := partExact 74 1 11 213 4 (by decide +kernel)
private theorem part_74_5 : Checked (smallInitial 74 1 11 213) 5 1 := partExact 74 1 11 213 5 (by decide +kernel)
private theorem part_74_6 : Checked (smallInitial 74 1 11 213) 6 1 := partExact 74 1 11 213 6 (by decide +kernel)
private theorem part_74_7 : Checked (smallInitial 74 1 11 213) 7 1 := partExact 74 1 11 213 7 (by decide +kernel)
private theorem part_74_8 : Checked (smallInitial 74 1 11 213) 8 1 := partExact 74 1 11 213 8 (by decide +kernel)
private theorem part_74_9 : Checked (smallInitial 74 1 11 213) 9 1 := partExact 74 1 11 213 9 (by decide +kernel)
private theorem part_74_10 : Checked (smallInitial 74 1 11 213) 10 1 := partExact 74 1 11 213 10 (by decide +kernel)

theorem Binary0074 : Checked flatInitial 74 1 :=
  mergeInitial (x:=74) (depth:=1) (count:=11) (salt:=213) (by decide)
    (joinExact (smallInitial 74 1 11 213) 0 5 5 6 11 rfl rfl
    (joinExact (smallInitial 74 1 11 213) 0 2 2 3 5 rfl rfl
    (joinExact (smallInitial 74 1 11 213) 0 1 1 1 2 rfl rfl
    part_74_0
    part_74_1)
    (joinExact (smallInitial 74 1 11 213) 2 1 3 2 3 rfl rfl
    part_74_2
    (joinExact (smallInitial 74 1 11 213) 3 1 4 1 2 rfl rfl
    part_74_3
    part_74_4)))
    (joinExact (smallInitial 74 1 11 213) 5 3 8 3 6 rfl rfl
    (joinExact (smallInitial 74 1 11 213) 5 1 6 2 3 rfl rfl
    part_74_5
    (joinExact (smallInitial 74 1 11 213) 6 1 7 1 2 rfl rfl
    part_74_6
    part_74_7))
    (joinExact (smallInitial 74 1 11 213) 8 1 9 2 3 rfl rfl
    part_74_8
    (joinExact (smallInitial 74 1 11 213) 9 1 10 1 2 rfl rfl
    part_74_9
    part_74_10))))

#print axioms Binary0074

end FormulaAvoidability.B5.Marked
