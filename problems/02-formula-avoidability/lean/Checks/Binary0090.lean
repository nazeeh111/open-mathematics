import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_90_0 : Checked (smallInitial 90 1 11 425) 0 1 := partExact 90 1 11 425 0 (by decide +kernel)
private theorem part_90_1 : Checked (smallInitial 90 1 11 425) 1 1 := partExact 90 1 11 425 1 (by decide +kernel)
private theorem part_90_2 : Checked (smallInitial 90 1 11 425) 2 1 := partExact 90 1 11 425 2 (by decide +kernel)
private theorem part_90_3 : Checked (smallInitial 90 1 11 425) 3 1 := partExact 90 1 11 425 3 (by decide +kernel)
private theorem part_90_4 : Checked (smallInitial 90 1 11 425) 4 1 := partExact 90 1 11 425 4 (by decide +kernel)
private theorem part_90_5 : Checked (smallInitial 90 1 11 425) 5 1 := partExact 90 1 11 425 5 (by decide +kernel)
private theorem part_90_6 : Checked (smallInitial 90 1 11 425) 6 1 := partExact 90 1 11 425 6 (by decide +kernel)
private theorem part_90_7 : Checked (smallInitial 90 1 11 425) 7 1 := partExact 90 1 11 425 7 (by decide +kernel)
private theorem part_90_8 : Checked (smallInitial 90 1 11 425) 8 1 := partExact 90 1 11 425 8 (by decide +kernel)
private theorem part_90_9 : Checked (smallInitial 90 1 11 425) 9 1 := partExact 90 1 11 425 9 (by decide +kernel)
private theorem part_90_10 : Checked (smallInitial 90 1 11 425) 10 1 := partExact 90 1 11 425 10 (by decide +kernel)
private theorem check90 : Checked flatInitial 90 1 :=
  mergeInitial (x:=90) (depth:=1) (count:=11) (salt:=425) (by decide)
    (joinExact (smallInitial 90 1 11 425) 0 5 5 6 11 rfl rfl
    (joinExact (smallInitial 90 1 11 425) 0 2 2 3 5 rfl rfl
    (joinExact (smallInitial 90 1 11 425) 0 1 1 1 2 rfl rfl
    part_90_0
    part_90_1)
    (joinExact (smallInitial 90 1 11 425) 2 1 3 2 3 rfl rfl
    part_90_2
    (joinExact (smallInitial 90 1 11 425) 3 1 4 1 2 rfl rfl
    part_90_3
    part_90_4)))
    (joinExact (smallInitial 90 1 11 425) 5 3 8 3 6 rfl rfl
    (joinExact (smallInitial 90 1 11 425) 5 1 6 2 3 rfl rfl
    part_90_5
    (joinExact (smallInitial 90 1 11 425) 6 1 7 1 2 rfl rfl
    part_90_6
    part_90_7))
    (joinExact (smallInitial 90 1 11 425) 8 1 9 2 3 rfl rfl
    part_90_8
    (joinExact (smallInitial 90 1 11 425) 9 1 10 1 2 rfl rfl
    part_90_9
    part_90_10))))
private theorem check91 : Checked flatInitial 91 1 := startExact 91 (by decide +kernel)

theorem Binary0090 : Checked flatInitial 90 2 :=
  (joinExact flatInitial 90 1 91 1 2 rfl rfl
    check90
    check91)

#print axioms Binary0090

end FormulaAvoidability.B5.Marked
