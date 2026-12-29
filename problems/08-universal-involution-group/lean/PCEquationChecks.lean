import PCChecks.Equations0000
import PCChecks.Equations0025
import PCChecks.Equations0050
import PCChecks.Equations0075
import PCChecks.Equations0100
import PCChecks.Equations0125
import PCChecks.Equations0175
import PCChecks.Equations0225
import PCChecks.Equations0300
import PCChecks.Equations0350
import PCChecks.Equations0400
import PCChecks.Equations0450
import PCChecks.Equations0500
import PCChecks.Equations0550
import PCChecks.Equations0650
import PCChecks.Equations0750
import PCChecks.Equations0900
import PCChecks.Equations1000
import PCChecks.Equations1100
import PCChecks.Equations1300
import PCChecks.Equations1500
import PCChecks.Equations1800
import PCChecks.Equations2200
import PCChecks.Equations2600
import PCChecks.Equations3000
import PCChecks.Equations3400
import PCChecks.Equations3800
import PCChecks.Equations4400
import PCChecks.Equations5000
import PCChecks.Equations5600
import PCChecks.Equations6200
import PCChecks.Equations6800
import PCChecks.Equations7400

/-!
Check every selected equation and all entries of the elimination witness
by kernel reduction. Each chunk checks a half-open interval of slots.
Each imported module proves an adjacent interval independently.
-/

namespace UniversalInvolutionGroup.PC.Certificate

theorem passesEquations : PassRange checkAt 0 7754 :=
  (PassRange.join (PassRange.join (PassRange.join (PassRange.join (PassRange.join passesEquationsFrom0
            passesEquationsFrom25)
          (PassRange.join passesEquationsFrom50
            passesEquationsFrom75))
        (PassRange.join (PassRange.join passesEquationsFrom100
            passesEquationsFrom125)
          (PassRange.join passesEquationsFrom175
            passesEquationsFrom225)))
      (PassRange.join (PassRange.join (PassRange.join passesEquationsFrom300
            passesEquationsFrom350)
          (PassRange.join passesEquationsFrom400
            passesEquationsFrom450))
        (PassRange.join (PassRange.join passesEquationsFrom500
            passesEquationsFrom550)
          (PassRange.join passesEquationsFrom650
            passesEquationsFrom750))))
    (PassRange.join (PassRange.join (PassRange.join (PassRange.join passesEquationsFrom900
            passesEquationsFrom1000)
          (PassRange.join passesEquationsFrom1100
            passesEquationsFrom1300))
        (PassRange.join (PassRange.join passesEquationsFrom1500
            passesEquationsFrom1800)
          (PassRange.join passesEquationsFrom2200
            passesEquationsFrom2600)))
      (PassRange.join (PassRange.join (PassRange.join passesEquationsFrom3000
            passesEquationsFrom3400)
          (PassRange.join passesEquationsFrom3800
            passesEquationsFrom4400))
        (PassRange.join (PassRange.join passesEquationsFrom5000
            passesEquationsFrom5600)
          (PassRange.join passesEquationsFrom6200
            (PassRange.join passesEquationsFrom6800
              passesEquationsFrom7400))))))

#print axioms passesEquations

end UniversalInvolutionGroup.PC.Certificate
