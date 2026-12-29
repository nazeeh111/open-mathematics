import PowerDomain

/-!
Kernel verification of the complete low-weight input columns.
Numbers are counts of assignments, including the zero assignments.
The proofs establish coverage independently of the generator.
-/

namespace UniversalInvolutionGroup.PC.Power

open Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def prefixData : Nat → Nat := sampleColumns% 1, 2, 0
def prefixCols := unaryCols prefixData
def prefixSize := 17

theorem prefix_cover (x : Index → Bool) (h : charge table.weight x letters ≤ 2) :
    ∃ k < prefixSize, bit prefixCols k = x := by
  refine sparse_coverage (ban := fun _ => []) (n := prefixSize) (d := 2)
    fin_mem (by simp) ?_ ?_ ?_ h
  · exact (fin_order _).imp (by simp)
  · decide +kernel
  · simp [Compatible]

def unaryData : Nat → Nat := sampleColumns% 1, 9, 1
def unary := unaryCols unaryData
def unarySize := 12166

theorem unary_cover (x : Index → Bool) (hx : Compatible marksBefore x)
    (h : charge table.weight x letters ≤ 9) :
    ∃ k < unarySize, bit unary k = x :=
  sparse_coverage fin_mem no_self order_letters
    (by decide +kernel : checks table.weight unary (usable unary marksBefore unarySize)
      unarySize 9 letters = true) hx h

#print axioms prefix_cover
#print axioms unary_cover

end UniversalInvolutionGroup.PC.Power
