# Bellman potential and occupancy flow

[Flow.lean](Flow.lean) formalizes the finite potential identity used in the [ordered-cut reduction](../README.md). It sums the local contributions over all draws and slot counts by reindexing acceptance mass and applying conservation to the next row. The theorem works over any commutative ring, so it applies to real occupancy masses and Bellman values.

Time `i` counts elapsed draws, so `V i j` corresponds to the written proof's value with `n-i` draws and `j` slots remaining. The variables `x` and `y` are the visiting and acceptance masses. In the written proof, `E` is the expected excess over the Bellman threshold. The Lean theorem assumes the local Bellman equation `V i j = V (i + 1) j + E i j` and occupancy conservation. It proves the full telescoping identity, including the case of one unit of initial mass at slot `k` and zero terminal potential.

The probability model, interlacing, representation by words, and layer integrals are in the written reduction.

Run these commands with Lean 4.19.0 and Mathlib v4.19.0.

```sh
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring
lake build
```
