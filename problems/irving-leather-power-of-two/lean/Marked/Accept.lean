import Check
open IrvingLeather.Eight

example : rows.length = 268 ∧ rows.Nodup ∧ rows.all stable = true := construction

example : tests.length = 59 ∧
    tests.all (fun (_, _, _, upper, need) => upper < need) = true := comparisons

example : stable [0,1,2,3,4,5,6,6] = false := by decide +kernel
example : stable [1,0,2,3,4,5,7,6] = true := by decide +kernel
example : stable [0,2,1,3,4,5,6,7] = false := by decide +kernel
#print axioms construction
#print axioms comparisons
#print axioms markedBound
#print axioms energyStep
