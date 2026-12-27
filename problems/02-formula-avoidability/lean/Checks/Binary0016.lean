import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check16 : Checked flatInitial 16 1 := startExact 16 (by decide +kernel)
private theorem check17 : Checked flatInitial 17 1 := startExact 17 (by decide +kernel)
private theorem check18 : Checked flatInitial 18 1 := startExact 18 (by decide +kernel)
private theorem check19 : Checked flatInitial 19 1 := startExact 19 (by decide +kernel)
private theorem check20 : Checked flatInitial 20 1 := startExact 20 (by decide +kernel)
private theorem check21 : Checked flatInitial 21 1 := startExact 21 (by decide +kernel)
private theorem check22 : Checked flatInitial 22 1 := startExact 22 (by decide +kernel)
private theorem check23 : Checked flatInitial 23 1 := startExact 23 (by decide +kernel)
private theorem check24 : Checked flatInitial 24 1 := startExact 24 (by decide +kernel)
private theorem check25 : Checked flatInitial 25 1 := startExact 25 (by decide +kernel)
private theorem check26 : Checked flatInitial 26 1 := startExact 26 (by decide +kernel)
private theorem check27 : Checked flatInitial 27 1 := startExact 27 (by decide +kernel)
private theorem check28 : Checked flatInitial 28 1 := startExact 28 (by decide +kernel)
private theorem check29 : Checked flatInitial 29 1 := startExact 29 (by decide +kernel)
private theorem check30 : Checked flatInitial 30 1 := startExact 30 (by decide +kernel)
private theorem check31 : Checked flatInitial 31 1 := startExact 31 (by decide +kernel)

theorem Binary0016 : Checked flatInitial 16 16 :=
  (joinExact flatInitial 16 8 24 8 16 rfl rfl
    (joinExact flatInitial 16 4 20 4 8 rfl rfl
    (joinExact flatInitial 16 2 18 2 4 rfl rfl
    (joinExact flatInitial 16 1 17 1 2 rfl rfl
    check16
    check17)
    (joinExact flatInitial 18 1 19 1 2 rfl rfl
    check18
    check19))
    (joinExact flatInitial 20 2 22 2 4 rfl rfl
    (joinExact flatInitial 20 1 21 1 2 rfl rfl
    check20
    check21)
    (joinExact flatInitial 22 1 23 1 2 rfl rfl
    check22
    check23)))
    (joinExact flatInitial 24 4 28 4 8 rfl rfl
    (joinExact flatInitial 24 2 26 2 4 rfl rfl
    (joinExact flatInitial 24 1 25 1 2 rfl rfl
    check24
    check25)
    (joinExact flatInitial 26 1 27 1 2 rfl rfl
    check26
    check27))
    (joinExact flatInitial 28 2 30 2 4 rfl rfl
    (joinExact flatInitial 28 1 29 1 2 rfl rfl
    check28
    check29)
    (joinExact flatInitial 30 1 31 1 2 rfl rfl
    check30
    check31))))

#print axioms Binary0016

end FormulaAvoidability.B5.Marked
