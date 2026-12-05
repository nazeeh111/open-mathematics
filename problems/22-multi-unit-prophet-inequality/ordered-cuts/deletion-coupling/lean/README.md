# Greedy deletion on a rejection row

[Row.lean](Row.lean) proves the rowwise step of the [deletion coupling](../README.md). Every feasible split dominates the greedy post-deletion sequence. The greedy sequence therefore has to satisfy the box constraints. Conversely, if those constraints hold and the last short entry is zero, the greedy sequence constructs nonnegative kept and deleted masses matching both rows, with zero post-deletion mass at both boundaries.

The interval Hall formulation and assembly of rows into a joint path flow are in the written proof.

With Lean 4.19.0 and the pinned Mathlib version, run:

```sh
lake update
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith
lake build
```

[KernelRigidity.lean](KernelRigidity.lean) verifies that the two rectangle edge inequalities and a tight terminal bound force every race deviation to vanish. It also verifies race dominance under rejection deletion and the positive-weight identification argument for finite joint laws. Run `lake env lean KernelRigidity.lean` after installing the pinned dependencies. The identification of the rectangle costs with the stochastic game and the canonical layer benchmark is proved in the [written argument](../single-layer-rigidity.md).

[Separator.lean](Separator.lean) proves when two binary paths separated in prefix selection counts can meet, and which incoming edge must be deterministic at a meeting. Run `lake env lean Separator.lean` after installing the pinned dependencies.
