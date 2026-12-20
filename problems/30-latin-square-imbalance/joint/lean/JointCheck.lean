import Equality
import JointGrid
import JointSign

/- Formal coverage for the equality criterion and the finite grid identities. -/
open Balance
#print axioms Layout.latin
#print axioms Layout.row_total
#print axioms Layout.even_distance
#print axioms Layout.equality
#print axioms Layout.lower
#print axioms Layout.long_degree
#print axioms Fold.distance

open Balance.Joint
#print axioms directions
#print axioms grid_sum
#print axioms grid_reindex
#print axioms weight_scale
#print axioms at_zero
#print axioms off_unit
#print axioms off_zero
#print axioms main_unit
#print axioms main_zero
#print axioms saw_grid
#print axioms saw_period
#print axioms sign_grid
#print axioms sign_reverse
#print axioms warp_strict
