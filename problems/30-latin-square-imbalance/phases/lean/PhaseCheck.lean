import Equality
import Prolong
import TripleSelection
import OffsetRows
import Mixing
import TwoModes
import FlatGap
import Exchange

/-! Dependencies of the finite results used in the paper. -/
open Balance
#print axioms Layout.latin
#print axioms Layout.row_total
#print axioms Layout.even_distance
#print axioms Layout.equality
#print axioms Layout.lower
#print axioms Layout.long_degree
#print axioms Fold.distance

open Balance.Phases
#print axioms Balance.Phases.System.marked
#print axioms Balance.Phases.System.latin
#print axioms Triple.double_cancel
#print axioms Triple.around
#print axioms Triple.rank_injective
#print axioms Triple.surj
#print axioms Triple.make_system
#print axioms Offset.covers
#print axioms Offset.disjoint
#print axioms Offset.selection
#print axioms Offset.patch_nonzero
#print axioms Offset.patch_input

#print axioms two_ranks
#print axioms three_sum
#print axioms distinct_slopes
#print axioms mixed_order
#print axioms folded_moment
#print axioms mode_sum
#print axioms first_mode_bound
#print axioms single_primitive
#print axioms rank_factor
#print axioms collision_mean
#print axioms signed_constant
#print axioms folded_code
#print axioms mark_count
#print axioms cut_distance
#print axioms counts
#print axioms within_cuts
#print axioms prefix_identity

#print axioms Exchange.latin
#print axioms Exchange.conserve
#print axioms Exchange.overlap
#print axioms Exchange.increase
