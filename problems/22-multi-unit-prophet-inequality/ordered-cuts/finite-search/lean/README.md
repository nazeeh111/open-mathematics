# Grid path and interpolation checks

[Grid.lean](Grid.lean) verifies the mathematical recurrences used in [the exact finite-search replay](../search.py).

- `Path` is an inductive relation for paths from the origin with selection and rejection steps, indexed by their endpoint and total cost. Edge costs are indexed by the departure vertex.
- `shortest_attained` gives a path at the dynamic program's value. `shortest_le_path` proves that value is at most the cost of every path to the same endpoint. Costs may be in any linearly ordered additive commutative monoid with order-preserving addition.
- The same theorems in the reverse order give the longest-path oracle. `longest_cell` explicitly identifies its interior recurrence as a max of the two incoming possibilities.
- `affine_interval_certificate` verifies that endpoint inequalities for shortest paths imply the inequality across the interval when edges and offsets are affine and a tangent upper-bounds the benchmark. It first follows the attaining interior path to both endpoints, then interpolates its endpoint bounds. The theorem covers a zero tangent value at an endpoint without division.

In the Python primal, the edge increment arriving at cell `(a,b)` is `(1-q)*x[a-1,b-1]` for a selection and `q*(1-x[a-1,b-1])` for a rejection. The initial axis increments are zero and the affine offset is `k*q`. In the dual, the selection edge in each row gets its suffix weight and the rejection edge has zero weight. These choices give the respective min and max recurrences.

The file verifies the mathematical recurrences and the generic interpolation implication. The Python loops and predecessor backtracking, the dual reduction to suffix weights, and the binomial tangent hypotheses are justified in the written finite-search explanation and exact replay.

The path theorems depend on `propext` and `Quot.sound`. The interval theorem additionally uses `Classical.choice`.

Use Lean 4.19.0 with the pinned Mathlib v4.19.0 revision.

```sh
lake update
lake exe cache get Mathlib.Algebra.Order.Group.MinMax Mathlib.Algebra.Order.Ring.Defs Mathlib.Tactic.Ring
lake build
```
