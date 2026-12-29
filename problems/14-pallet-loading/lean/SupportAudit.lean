import PaperProfiles
import SupportDepth
import SupportFamily
import SupportBits

/-! Reopen the public theorems from the staged modules in one Lean
environment. The examples test the same reader on a failed request,
on a realizable count and on a count that escapes all probes. -/

open PalletLoading.Support

example : verify 1189 841 37 26 1039 ⟨27,19,27,19,19⟩ ⟨27,19,27,19,19⟩ = true := by
  decide

example : verify 1189 841 37 26 1038 ⟨27,19,27,19,19⟩ ⟨27,19,27,19,19⟩ = false := by
  decide

example : verify 14 13 3 4 15 Fourteen.lower Fourteen.upper = true := by decide

example : verify 14 13 3 4 14 Fourteen.lower Fourteen.upper = false := by decide

example : verify 24 22 3 5 35 ⟨12,20,11,20,20⟩ ⟨3,6,4,6,6⟩ = false := by decide

example : verify 14 13 3 4 15 ⟨4,5,4,6,0⟩ Fourteen.upper = false := by decide

#print axioms PalletLoading.Scaling.step
#print axioms PalletLoading.Scaling.transport
#print axioms PalletLoading.Scaling.rational
#print axioms PalletLoading.Scaling.profiles
#print axioms PalletLoading.Scaling.area
#print axioms PalletLoading.Scaling.with_bar
#print axioms PalletLoading.Paper.thirteen
#print axioms PalletLoading.Paper.yes_1038
#print axioms PalletLoading.Paper.exact_count
#print axioms PalletLoading.Paper.reduced_count
#print axioms PalletLoading.Paper.all_equivalent
#print axioms PalletLoading.Paper.five_iff
#print axioms PalletLoading.Paper.parameters
#print axioms PalletLoading.Paper.unique_minimum
#print axioms PalletLoading.Paper.count_of_five
#print axioms PalletLoading.Paper.down
#print axioms PalletLoading.Paper.up
#print axioms PalletLoading.Paper.same_count
#print axioms PalletLoading.Paper.equivalent
#print axioms PalletLoading.Paper.margins
#print axioms PalletLoading.Paper.basis
#print axioms PalletLoading.Paper.least
#print axioms PalletLoading.Paper.minimum
#print axioms PalletLoading.Paper.shortage
#print axioms PalletLoading.Paper.upper
#print axioms PalletLoading.Paper.no_1039
#print axioms PalletLoading.Paper.strict_A1
#print axioms PalletLoading.Paper.other_bounds
#print axioms PalletLoading.Support.wall_iff
#print axioms PalletLoading.Support.exchange
#print axioms PalletLoading.Support.Path.bound
#print axioms PalletLoading.Support.longest
#print axioms PalletLoading.Support.transport
#print axioms PalletLoading.Support.simultaneous
#print axioms PalletLoading.Support.split
#print axioms PalletLoading.Support.modular
#print axioms PalletLoading.Support.compatible
#print axioms PalletLoading.Support.Compatible.caps
#print axioms PalletLoading.Support.Compatible.walls
#print axioms PalletLoading.Support.supports
#print axioms PalletLoading.Support.common
#print axioms PalletLoading.Support.enlarge
#print axioms PalletLoading.Support.compatible_iff
#print axioms PalletLoading.Support.Probe.span_iff
#print axioms PalletLoading.Support.verify_iff
#print axioms PalletLoading.Support.verify_sound
#print axioms PalletLoading.Support.Pass.turn
#print axioms PalletLoading.Support.clip
#print axioms PalletLoading.Support.Peak.stops_bits
#print axioms PalletLoading.Support.Peak.stable
#print axioms PalletLoading.Support.wall_bits
#print axioms PalletLoading.Support.Fourteen.three_sums
#print axioms PalletLoading.Support.Fourteen.all_common
#print axioms PalletLoading.Support.Fourteen.conflict
#print axioms PalletLoading.Support.Fourteen.exact_count
#print axioms PalletLoading.Support.perturb
#print axioms PalletLoading.Support.primitive
#print axioms PalletLoading.Support.invariant
#print axioms PalletLoading.Support.gap_family
#print axioms PalletLoading.Support.separation_family
#print axioms PalletLoading.Support.Gap.admitted
#print axioms PalletLoading.Support.Gap.only_split
#print axioms PalletLoading.Support.Gap.no_certificate
#print axioms PalletLoading.Support.interval_iff
#print axioms PalletLoading.Support.pairwise
#print axioms PalletLoading.Support.Gap.no_35
#print axioms PalletLoading.Support.Gap.yes_34
#print axioms PalletLoading.Support.Gap.exact_count
#print axioms PalletLoading.Support.Gap.relaxed_count
#print axioms PalletLoading.Support.Gap.incomplete
#print axioms PalletLoading.Support.Peak.evaluate_iff
#print axioms PalletLoading.Support.wall_le_iff
#print axioms PalletLoading.Support.wall_eq
#print axioms PalletLoading.Support.Rays.two
#print axioms PalletLoading.Support.fail_transfer
#print axioms PalletLoading.Support.short_iff
#print axioms PalletLoading.Support.bounded_iff
#print axioms PalletLoading.Support.scale_bar
#print axioms PalletLoading.Support.UnitTests.test
#print axioms PalletLoading.Support.UnitTests.cap
#print axioms PalletLoading.Support.units_iff
#print axioms PalletLoading.Support.radius_lt
#print axioms PalletLoading.Support.bits_iff
