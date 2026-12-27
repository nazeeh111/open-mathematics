import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_66_0 : Checked (smallInitial 66 0 6 391) 0 1 := partExact 66 0 6 391 0 (by decide +kernel)
private theorem part_66_1 : Checked (smallInitial 66 0 6 391) 1 1 := partExact 66 0 6 391 1 (by decide +kernel)
private theorem part_66_2 : Checked (smallInitial 66 0 6 391) 2 1 := partExact 66 0 6 391 2 (by decide +kernel)
private theorem part_66_3 : Checked (smallInitial 66 0 6 391) 3 1 := partExact 66 0 6 391 3 (by decide +kernel)
private theorem part_66_4 : Checked (smallInitial 66 0 6 391) 4 1 := partExact 66 0 6 391 4 (by decide +kernel)
private theorem part_66_5 : Checked (smallInitial 66 0 6 391) 5 1 := partExact 66 0 6 391 5 (by decide +kernel)

theorem Binary0066 : Checked flatInitial 66 1 :=
  mergeInitial (x:=66) (depth:=0) (count:=6) (salt:=391) (by decide)
    (joinExact (smallInitial 66 0 6 391) 0 3 3 3 6 rfl rfl
    (joinExact (smallInitial 66 0 6 391) 0 1 1 2 3 rfl rfl
    part_66_0
    (joinExact (smallInitial 66 0 6 391) 1 1 2 1 2 rfl rfl
    part_66_1
    part_66_2))
    (joinExact (smallInitial 66 0 6 391) 3 1 4 2 3 rfl rfl
    part_66_3
    (joinExact (smallInitial 66 0 6 391) 4 1 5 1 2 rfl rfl
    part_66_4
    part_66_5)))

#print axioms Binary0066

end FormulaAvoidability.B5.Marked
