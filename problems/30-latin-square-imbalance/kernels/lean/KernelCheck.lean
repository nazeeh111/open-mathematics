import Equality
import Transport
import Marginal

/- Formal coverage for the equality criterion, grid transport and marginal equations. -/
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

open Balance.Kernels
#print axioms twice_phase
#print axioms reindex_weight
#print axioms equalize
#print axioms two_sums
#print axioms one_sums
#print axioms transport_grid
#print axioms row_marginal
#print axioms column_marginal
#print axioms compatible
#print axioms gauge
#print axioms quadratic_form
#print axioms tied
#print axioms equal_shift
#print axioms away_from_ties
#print axioms close_pair_bound
