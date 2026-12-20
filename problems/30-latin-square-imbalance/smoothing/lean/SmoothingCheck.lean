import BaseFormula
import Frequency
import SignCost

/-! Dependency audit for the finite parts of the manuscript. -/
open Balance
#print axioms Layout.equality
#print axioms Layout.long_degree
#print axioms Fold.raw_generic
#print axioms Fold.reduced_minus
#print axioms Prime.specified
#print axioms Prime.not_optimal
open Balance.Smoothing
#print axioms overlap_zero
#print axioms ordinary
#print axioms Smoothing.opposite
#print axioms edited_latin
#print axioms Runs.opposite
#print axioms Runs.back
#print axioms Runs.shift_of_fits
#print axioms Runs.unchanged
#print axioms Runs.involutive
#print axioms Runs.realized
#print axioms Runs.movement
#print axioms Runs.latin
#print axioms Runs.applied
#print axioms Runs.changed_distance
#print axioms product_latin
#print axioms product_distance
#print axioms edited_distance
#print axioms inverse_cost
#print axioms row_error
#print axioms total_error
#print axioms window_of_cost
#print axioms edge_error
#print axioms exact_edge
#print axioms symmetrize
#print axioms linearization
#print axioms Index.primitive
#print axioms Index.resonance
#print axioms Index.no_diagonal
#print axioms Index.zero_mode
#print axioms Index.affine_mode
#print axioms factors
#print axioms coefficient
#print axioms main_term
#print axioms bounded_scale
