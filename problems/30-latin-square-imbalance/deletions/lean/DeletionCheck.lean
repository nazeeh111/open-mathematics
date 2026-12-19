import Comparison
import Kernel
import Resonance
import OneCut
import StripFlow

/-! Logical dependencies of the parts checked by Lean. -/
open Balance
#print axioms Layout.equality
#print axioms Layout.long_degree
#print axioms Frame.cuts
#print axioms Comparison.gram_dot
#print axioms Comparison.diagonal_part
#print axioms Comparison.scalar
#print axioms Comparison.energy_shift
#print axioms Comparison.dual
#print axioms Comparison.transport
#print axioms Kernel.corner
#print axioms Kernel.sameOrder
#print axioms Kernel.residual_nonneg
#print axioms Kernel.upper
#print axioms Kernel.noBend
#print axioms Kernel.point
#print axioms Kernel.deletion
#print axioms Kernel.normalization
#print axioms StripFlow.one_transfer
#print axioms StripFlow.net
#print axioms StripFlow.multiplicity
#print axioms StripFlow.regular
#print axioms StripFlow.latin
#print axioms StripFlow.expansion

#print axioms OneCut.mean_piece
#print axioms OneCut.row_zero
#print axioms OneCut.preserved_symm
#print axioms OneCut.charge
#print axioms OneCut.test
#print axioms Resonance.curve_bound
#print axioms Resonance.loss_bound
#print axioms Resonance.gain_range
#print axioms Resonance.sum_zero
#print axioms Resonance.one
#print axioms Resonance.lower
#print axioms Resonance.envelope
#print axioms Resonance.no_correction
