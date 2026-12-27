import Blocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_94_0 : Checked (smallInitial 94 1 23 285) 0 1 := by decide +kernel
private theorem part_94_1 : Checked (smallInitial 94 1 23 285) 1 1 := by decide +kernel
private theorem part_94_2 : Checked (smallInitial 94 1 23 285) 2 1 := by decide +kernel
private theorem part_94_3 : Checked (smallInitial 94 1 23 285) 3 1 := by decide +kernel
private theorem part_94_4 : Checked (smallInitial 94 1 23 285) 4 1 := by decide +kernel
private theorem part_94_5 : Checked (smallInitial 94 1 23 285) 5 1 := by decide +kernel
private theorem part_94_6 : Checked (smallInitial 94 1 23 285) 6 1 := by decide +kernel
private theorem part_94_7 : Checked (smallInitial 94 1 23 285) 7 1 := by decide +kernel
private theorem part_94_8 : Checked (smallInitial 94 1 23 285) 8 1 := by decide +kernel
private theorem part_94_9 : Checked (smallInitial 94 1 23 285) 9 1 := by decide +kernel
private theorem part_94_10 : Checked (smallInitial 94 1 23 285) 10 1 := by decide +kernel
private theorem part_94_11 : Checked (smallInitial 94 1 23 285) 11 1 := by decide +kernel
private theorem part_94_12 : Checked (smallInitial 94 1 23 285) 12 1 := by decide +kernel
private theorem part_94_13 : Checked (smallInitial 94 1 23 285) 13 1 := by decide +kernel
private theorem part_94_14 : Checked (smallInitial 94 1 23 285) 14 1 := by decide +kernel
private theorem part_94_15 : Checked (smallInitial 94 1 23 285) 15 1 := by decide +kernel
private theorem part_94_16 : Checked (smallInitial 94 1 23 285) 16 1 := by decide +kernel
private theorem part_94_17 : Checked (smallInitial 94 1 23 285) 17 1 := by decide +kernel
private theorem part_94_18 : Checked (smallInitial 94 1 23 285) 18 1 := by decide +kernel
private theorem part_94_19 : Checked (smallInitial 94 1 23 285) 19 1 := by decide +kernel
private theorem part_94_20 : Checked (smallInitial 94 1 23 285) 20 1 := by decide +kernel
private theorem part_94_21 : Checked (smallInitial 94 1 23 285) 21 1 := by decide +kernel
private theorem part_94_22 : Checked (smallInitial 94 1 23 285) 22 1 := by decide +kernel

theorem Binary0094 : Checked flatInitial 94 1 :=
  mergeInitial (x:=94) (depth:=1) (count:=23) (salt:=285) (by decide)
    (Checked.join (Checked.join (Checked.join (Checked.join part_94_0
    part_94_1)
    (Checked.join part_94_2
    (Checked.join part_94_3
    part_94_4)))
    (Checked.join (Checked.join part_94_5
    (Checked.join part_94_6
    part_94_7))
    (Checked.join part_94_8
    (Checked.join part_94_9
    part_94_10))))
    (Checked.join (Checked.join (Checked.join part_94_11
    (Checked.join part_94_12
    part_94_13))
    (Checked.join part_94_14
    (Checked.join part_94_15
    part_94_16)))
    (Checked.join (Checked.join part_94_17
    (Checked.join part_94_18
    part_94_19))
    (Checked.join part_94_20
    (Checked.join part_94_21
    part_94_22)))))

#print axioms Binary0094

end FormulaAvoidability.B5.Marked
