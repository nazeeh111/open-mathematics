import PowerDomain

/-! Packed domain of the two-input Boolean calculation. -/

namespace UniversalInvolutionGroup.PC.Power

open Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def pairData : Nat → Nat := sampleColumns% 2, 10, 1
def binary := binaryCols pairData
def binarySize := 481516

theorem binary_cover (x : Two → Bool) (hx : Compatible pairBan x)
    (h : charge pairWeight x pairLetters ≤ 10) :
    ∃ k < binarySize, bit binary k = x :=
  sparse_coverage all_pairLetters pair_no_self order_pairLetters
    (by decide +kernel : checks pairWeight binary (usable binary pairBan binarySize)
      binarySize 10 pairLetters = true) hx h

#print axioms binary_cover

end UniversalInvolutionGroup.PC.Power
