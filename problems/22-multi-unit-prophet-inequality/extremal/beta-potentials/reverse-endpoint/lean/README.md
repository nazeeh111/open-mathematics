# Bernstein endpoint extraction

[Endpoint.lean](Endpoint.lean) indexes the Bernstein weights by the number of failures. A zero slack at the final index leaves a factor of one minus the retention parameter. The remaining polynomial is continuous at one and evaluates there to the horizon times the next-to-last slack.

The eventual lower inequality and the limit of its normalized lower bound are hypotheses. The Lean proof extracts the endpoint bound from them. The stochastic arguments establishing those hypotheses are separate.

With Lean 4.19.0 and the pinned Mathlib revision:

```sh
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Nat.Choose.Basic Mathlib.Topology.Algebra.Ring.Real Mathlib.Topology.Algebra.Monoid Mathlib.Tactic.Ring
lake build
```
