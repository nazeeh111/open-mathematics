import ExactBlocks

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem check32 : Checked flatInitial 32 1 := startExact 32 (by decide +kernel)
private theorem check33 : Checked flatInitial 33 1 := startExact 33 (by decide +kernel)
private theorem check34 : Checked flatInitial 34 1 := startExact 34 (by decide +kernel)
private theorem check35 : Checked flatInitial 35 1 := startExact 35 (by decide +kernel)
private theorem check36 : Checked flatInitial 36 1 := startExact 36 (by decide +kernel)
private theorem check37 : Checked flatInitial 37 1 := startExact 37 (by decide +kernel)
private theorem check38 : Checked flatInitial 38 1 := startExact 38 (by decide +kernel)
private theorem check39 : Checked flatInitial 39 1 := startExact 39 (by decide +kernel)
private theorem check40 : Checked flatInitial 40 1 := startExact 40 (by decide +kernel)
private theorem check41 : Checked flatInitial 41 1 := startExact 41 (by decide +kernel)
private theorem check42 : Checked flatInitial 42 1 := startExact 42 (by decide +kernel)
private theorem check43 : Checked flatInitial 43 1 := startExact 43 (by decide +kernel)
private theorem check44 : Checked flatInitial 44 1 := startExact 44 (by decide +kernel)
private theorem check45 : Checked flatInitial 45 1 := startExact 45 (by decide +kernel)
private theorem check46 : Checked flatInitial 46 1 := startExact 46 (by decide +kernel)
private theorem check47 : Checked flatInitial 47 1 := startExact 47 (by decide +kernel)

theorem Binary0032 : Checked flatInitial 32 16 :=
  (joinExact flatInitial 32 8 40 8 16 rfl rfl
    (joinExact flatInitial 32 4 36 4 8 rfl rfl
    (joinExact flatInitial 32 2 34 2 4 rfl rfl
    (joinExact flatInitial 32 1 33 1 2 rfl rfl
    check32
    check33)
    (joinExact flatInitial 34 1 35 1 2 rfl rfl
    check34
    check35))
    (joinExact flatInitial 36 2 38 2 4 rfl rfl
    (joinExact flatInitial 36 1 37 1 2 rfl rfl
    check36
    check37)
    (joinExact flatInitial 38 1 39 1 2 rfl rfl
    check38
    check39)))
    (joinExact flatInitial 40 4 44 4 8 rfl rfl
    (joinExact flatInitial 40 2 42 2 4 rfl rfl
    (joinExact flatInitial 40 1 41 1 2 rfl rfl
    check40
    check41)
    (joinExact flatInitial 42 1 43 1 2 rfl rfl
    check42
    check43))
    (joinExact flatInitial 44 2 46 2 4 rfl rfl
    (joinExact flatInitial 44 1 45 1 2 rfl rfl
    check44
    check45)
    (joinExact flatInitial 46 1 47 1 2 rfl rfl
    check46
    check47))))

#print axioms Binary0032

end FormulaAvoidability.B5.Marked
