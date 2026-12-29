import PCColumns

/-!
Independently verify all assignments of binary variables to descending
pairs. Columns are one-based in the packed table. Zero denotes an
empty assignment and must be justified by the test.
-/

namespace UniversalInvolutionGroup.PC.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem passesNumbering_0 : PassRange rowTest 0 64 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_64 : PassRange rowTest 64 96 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_96 : PassRange rowTest 96 128 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_128 : PassRange rowTest 128 156 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_156 : PassRange rowTest 156 184 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_184 : PassRange rowTest 184 208 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_208 : PassRange rowTest 208 230 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_230 : PassRange rowTest 230 250 :=
  of_rangeTest (by decide +kernel)

private theorem passesNumbering_250 : PassRange rowTest 250 268 :=
  of_rangeTest (by decide +kernel)

theorem passesNumbering : PassRange rowTest 0 268 :=
  (PassRange.join (PassRange.join (PassRange.join passesNumbering_0
    passesNumbering_64)
    (PassRange.join passesNumbering_96
    passesNumbering_128))
    (PassRange.join (PassRange.join passesNumbering_156
    passesNumbering_184)
    (PassRange.join passesNumbering_208
    (PassRange.join passesNumbering_230
    passesNumbering_250))))

#print axioms passesNumbering

end UniversalInvolutionGroup.PC.Certificate
