import TracePairs
import Insert
import Levels
import Twelve
import SlotDistance
import Displacement
import ListLift
import PrefixCheck
import Completion
import Correction
import Shift

/-! Dependency audit for the interval and prescription results. -/
open Balance

#print axioms Groups.regular_matching
#print axioms Groups.complete
#print axioms Groups.four_intervals
#print axioms Groups.realize
#print axioms Selected.realize
#print axioms Selected.antipodal
#print axioms Selected.forced_upper
#print axioms Frame.radius
#print axioms Correction.correction
#print axioms Groups.exceptions
#print axioms Groups.lift_count
#print axioms Groups.allocate
#print axioms Groups.decompose
#print axioms Groups.place
#print axioms Groups.packets
#print axioms Groups.packet_counts
#print axioms Groups.packet_partition
#print axioms Groups.centered_classes
#print axioms Groups.centered_nonempty
#print axioms Groups.make_band
#print axioms Groups.Recipe.latin
#print axioms Groups.Recipe.failure_bound
#print axioms Partition.within_cost
#print axioms Partition.move_cost
#print axioms Partition.stable_internal
#print axioms Partition.stable_blocks
#print axioms Partition.window_blocks
#print axioms Partition.respect_limit
#print axioms Groups.quota
#print axioms Groups.bipartite_round
#print axioms Groups.odd_margins
#print axioms Groups.even_margins
#print axioms Groups.requests_of_packets
#print axioms Groups.slot_requests
#print axioms Groups.Slots.realize_slots
#print axioms Groups.Slots.distances
#print axioms Groups.Slots.final_slot
#print axioms Delay.eval_reduce
#print axioms Twelve.certificate
#print axioms Twelve.right_inverse
#print axioms Twelve.variations
#print axioms Twelve.levels
#print axioms Insert.identity
#print axioms Insert.consecutive
#print axioms Insert.tune
#print axioms Insert.slope
#print axioms Insert.cancel

#print axioms TracePairs.punctured
#print axioms TracePairs.center_cancel
#print axioms TracePairs.height_coefficient
