# Earlier Lean 4.19 calculations

For the current all-field homology theorem, see the [Lean 4.33.1 development](../homology/README.md). This directory preserves the original computations and their narrower scope.

The sources use Lean 4.19.0 and its standard library. Run these commands here with the pinned toolchain. The first compile produces the local module imported by the flag-chain calculation.

```sh
lean -o Certificate.olean Certificate.lean
LEAN_PATH=. lean Counterexample.lean
LEAN_PATH=. lean IntegralChains.lean
LEAN_PATH=. lean FlagChains.lean
lean PrefixBound.lean
lean RowOperations.lean
```

**Concrete filtrations.** `Certificate.lean` verifies that both orders contain exactly the 66 edges of the complete graph once each. It evaluates the component-count formulas on all 67 snapshots, including the empty graph, and checks the sums 520 and 519. It also bounds the finite balanced prefix-rank model and the saturated clique-growth recurrence. Part-contiguous vertex labels implement the same bipartite growth pattern as the manuscript. After one part becomes connected all completions have the same zero trace.

**Dominance and signed chains.** `Counterexample.lean` disproves balanced dominance within the admissible bipartite-pivot subclass under the component-count score. Its theorem has no axiom dependencies. `IntegralChains.lean` constructs the signed vertex boundary of each new edge and the triangle boundaries of the new flag faces. It stores positive and negative coordinates separately, rejects operations that would require a coefficient outside −1, 0, 1, and checks both entire traces by kernel reduction. The two computed traces match the component-count model at all 67 snapshots. The totals and the failure of 519 as a global bound for successful signed-rank computations follow without a certificate hypothesis. The final signed-chain theorem uses only Lean's standard `propext`. Neither calculation uses native evaluation as a proof rule. Allow several minutes for kernel reduction.

**All edge orders over the two-element field.** `FlagChains.lean` builds the two boundary matrices independently using bit-vector columns and XOR elimination. Its score is defined for every edge permutation. The kernel checks both complete traces and proves that the balanced order fails to dominate all permutations of the 66 edges for this score. The final theorem depends only on the standard `propext` and `Quot.sound`. This second check can take several minutes.

**Supporting lemmas.** `PrefixBound.lean` consolidates a finite list of bipartite component sizes while preserving the rank sum and bounding edge capacity. `RowOperations.lean` proves invertibility of elementary signed shears and preservation of zero systems under the stated generic additive laws.

**Formal scope.** The formal computations use explicit finite definitions. Their identification with reduced simplicial homology via rank–nullity, and the identification of the source's Theorem 31 filtration with the balanced representative, are justified in the manuscript. This earlier development does not import a simplicial homology library or formalize Theorem 31.
