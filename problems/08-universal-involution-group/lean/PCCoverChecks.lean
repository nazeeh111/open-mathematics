import PCChecks.Overlaps0000
import PCChecks.Overlaps0013
import PCChecks.Overlaps0019
import PCChecks.Overlaps0025
import PCChecks.Overlaps0031
import PCChecks.Overlaps0037
import PCChecks.Overlaps0045
import PCChecks.Overlaps0053
import PCChecks.Overlaps0060
import PCChecks.Overlaps0072
import PCChecks.Overlaps0084
import PCChecks.Overlaps0096
import PCChecks.Overlaps0116
import PCChecks.Overlaps0140
import PCChecks.Overlaps0164
import PCChecks.Overlaps0204

/-!
Kernel checks for all remaining critical triples of total weight at most ten.
A reference to the upper list merely postpones the corresponding check
to its named slot. The proof combining both lists verifies the addresses.
Each imported module proves an adjacent interval independently.
-/

namespace UniversalInvolutionGroup.PC.Certificate

theorem passesCover : PassRange coverAt 0 224 :=
  (PassRange.join (PassRange.join (PassRange.join (PassRange.join passesCoverFrom0
          passesCoverFrom13)
        (PassRange.join passesCoverFrom19
          passesCoverFrom25))
      (PassRange.join (PassRange.join passesCoverFrom31
          passesCoverFrom37)
        (PassRange.join passesCoverFrom45
          passesCoverFrom53)))
    (PassRange.join (PassRange.join (PassRange.join passesCoverFrom60
          passesCoverFrom72)
        (PassRange.join passesCoverFrom84
          passesCoverFrom96))
      (PassRange.join (PassRange.join passesCoverFrom116
          passesCoverFrom140)
        (PassRange.join passesCoverFrom164
          passesCoverFrom204))))

#print axioms passesCover

end UniversalInvolutionGroup.PC.Certificate
