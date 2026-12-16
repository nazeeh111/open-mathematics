import Replay

/-!
Small regression suite run entirely by kernel reduction. It includes the
three exact boundary enclosures, tests on both sides of the cutoffs,
an excluded box and an unresolved search with a one-node budget.
-/

set_option maxHeartbeats 950000
set_option maxRecDepth 15000

theorem grid_controls : controls 1 = true := by decide +kernel

#print axioms grid_controls
