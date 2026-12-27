import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check4 : Checked flatInitial 4 1 := startExact 4 (by decide +kernel)
private theorem check5 : Checked flatInitial 5 1 := startExact 5 (by decide +kernel)
private theorem check6 : Checked flatInitial 6 1 := startExact 6 (by decide +kernel)
private theorem check7 : Checked flatInitial 7 1 := startExact 7 (by decide +kernel)
private theorem check8 : Checked flatInitial 8 1 := startExact 8 (by decide +kernel)
private theorem check9 : Checked flatInitial 9 1 := startExact 9 (by decide +kernel)
private theorem check10 : Checked flatInitial 10 1 := startExact 10 (by decide +kernel)
private theorem check11 : Checked flatInitial 11 1 := startExact 11 (by decide +kernel)
private theorem check12 : Checked flatInitial 12 1 := startExact 12 (by decide +kernel)
private theorem check13 : Checked flatInitial 13 1 := startExact 13 (by decide +kernel)
private theorem check14 : Checked flatInitial 14 1 := startExact 14 (by decide +kernel)
private theorem check15 : Checked flatInitial 15 1 := startExact 15 (by decide +kernel)

theorem Binary0004 : Checked flatInitial 4 12 :=
  (joinExact flatInitial 4 6 10 6 12 rfl rfl
    (joinExact flatInitial 4 3 7 3 6 rfl rfl
    (joinExact flatInitial 4 1 5 2 3 rfl rfl
    check4
    (joinExact flatInitial 5 1 6 1 2 rfl rfl
    check5
    check6))
    (joinExact flatInitial 7 1 8 2 3 rfl rfl
    check7
    (joinExact flatInitial 8 1 9 1 2 rfl rfl
    check8
    check9)))
    (joinExact flatInitial 10 3 13 3 6 rfl rfl
    (joinExact flatInitial 10 1 11 2 3 rfl rfl
    check10
    (joinExact flatInitial 11 1 12 1 2 rfl rfl
    check11
    check12))
    (joinExact flatInitial 13 1 14 2 3 rfl rfl
    check13
    (joinExact flatInitial 14 1 15 1 2 rfl rfl
    check14
    check15))))

#print axioms Binary0004

end FormulaAvoidability.B5.Marked
