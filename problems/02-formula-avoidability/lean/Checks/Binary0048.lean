import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check48 : Checked flatInitial 48 1 := startExact 48 (by decide +kernel)
private theorem check49 : Checked flatInitial 49 1 := startExact 49 (by decide +kernel)
private theorem check50 : Checked flatInitial 50 1 := startExact 50 (by decide +kernel)
private theorem check51 : Checked flatInitial 51 1 := startExact 51 (by decide +kernel)
private theorem check52 : Checked flatInitial 52 1 := startExact 52 (by decide +kernel)
private theorem check53 : Checked flatInitial 53 1 := startExact 53 (by decide +kernel)
private theorem check54 : Checked flatInitial 54 1 := startExact 54 (by decide +kernel)
private theorem check55 : Checked flatInitial 55 1 := startExact 55 (by decide +kernel)
private theorem check56 : Checked flatInitial 56 1 := startExact 56 (by decide +kernel)
private theorem check57 : Checked flatInitial 57 1 := startExact 57 (by decide +kernel)
private theorem check58 : Checked flatInitial 58 1 := startExact 58 (by decide +kernel)
private theorem check59 : Checked flatInitial 59 1 := startExact 59 (by decide +kernel)
private theorem check60 : Checked flatInitial 60 1 := startExact 60 (by decide +kernel)
private theorem check61 : Checked flatInitial 61 1 := startExact 61 (by decide +kernel)
private theorem check62 : Checked flatInitial 62 1 := startExact 62 (by decide +kernel)
private theorem check63 : Checked flatInitial 63 1 := startExact 63 (by decide +kernel)

theorem Binary0048 : Checked flatInitial 48 16 :=
  (joinExact flatInitial 48 8 56 8 16 rfl rfl
    (joinExact flatInitial 48 4 52 4 8 rfl rfl
    (joinExact flatInitial 48 2 50 2 4 rfl rfl
    (joinExact flatInitial 48 1 49 1 2 rfl rfl
    check48
    check49)
    (joinExact flatInitial 50 1 51 1 2 rfl rfl
    check50
    check51))
    (joinExact flatInitial 52 2 54 2 4 rfl rfl
    (joinExact flatInitial 52 1 53 1 2 rfl rfl
    check52
    check53)
    (joinExact flatInitial 54 1 55 1 2 rfl rfl
    check54
    check55)))
    (joinExact flatInitial 56 4 60 4 8 rfl rfl
    (joinExact flatInitial 56 2 58 2 4 rfl rfl
    (joinExact flatInitial 56 1 57 1 2 rfl rfl
    check56
    check57)
    (joinExact flatInitial 58 1 59 1 2 rfl rfl
    check58
    check59))
    (joinExact flatInitial 60 2 62 2 4 rfl rfl
    (joinExact flatInitial 60 1 61 1 2 rfl rfl
    check60
    check61)
    (joinExact flatInitial 62 1 63 1 2 rfl rfl
    check62
    check63))))

#print axioms Binary0048

end FormulaAvoidability.B5.Marked
