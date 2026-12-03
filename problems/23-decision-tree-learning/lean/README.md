# Leaf extraction certificate

`LeafExtraction.lean` proves the finite counting step in the Fourier leaf
extraction argument. It works over nonnegative integers scaled by a common
positive denominator `scale`. The normalized correlation threshold is
`alpha / scale`, and each leaf stores its depth, its scaled contribution, and
a list of scaled Fourier coefficient magnitudes.

For a leaf of depth `d`, the theorem assumes that its contribution is at most
its uniform mass `2⁻ᵈ`, there are at most `2ᵈ` terms, and the sum of their
magnitudes bounds the contribution multiplied by `2ᵈ`. If the sum of the leaf
contributions reaches the correlation threshold and there are at most `size`
leaves, the theorem returns a leaf and one of its terms. Both magnitudes are
at least `alpha / (scale * size)`, and `2ᵈ ≤ scale * size / alpha`. Lean
checks these conclusions after clearing denominators.

For the application on the uniform Boolean cube, use the absolute value of
the signed correlation on each leaf as its nonnegative contribution. The
leaf indicator's Fourier expansion supplies the term count and triangle
bound. The expansion and the passage from global correlation to the sum of
leaf contributions are assumptions of this certificate's application. This
certificate covers rational data, including all the correlations of Boolean
functions on the finite cube.

Run from this directory. Lean 4.19.0 uses only its bundled library.

```sh
build_dir="$(mktemp -d)"
nstack-extra lean -o "$build_dir/LeafExtraction.olean" LeafExtraction.lean
LEAN_PATH="$build_dir" nstack-extra lean Acceptance.lean
```

`Acceptance.lean` imports the proof, checks a fixture that excludes a deeper
leaf and a coefficient below threshold, and checks a depth-zero equality
case. Its axiom report lists only `propext` and `Quot.sound`.

## Capped frontier certificate

`Frontier.lean` defines finite full binary tree shapes and their cells at a
nonnegative depth cap `k`. A leaf at depth `d < k` covers `2^(k - d)`
cells. Every node at depth `k` contributes one frontier cell, including
leaves at exactly that depth. The coverage theorem proves that the shallow
cells and frontier cells sum to `2^k`. The popcount theorem bounds the
number of shallow leaves below by the number of ones in the binary
expansion of `2^k - frontierCount`. The proof uses the fact that adding
a power of two increases the popcount by at most one, including when a
carry propagates.

```sh
nstack-extra lean -o "$build_dir/Frontier.olean" Frontier.lean
LEAN_PATH="$build_dir" nstack-extra lean FrontierAcceptance.lean
```

`FrontierAcceptance.lean` checks a tight example, a binary carry, and the
depth-zero convention. The two frontier theorems use only `propext`
and `Quot.sound`.

## Adaptive influence rankings

`GreedyGate.lean` abstracts a query's adjusted score, the common larger score of residual data bits in each block and the budget of exceptional layers. Lean derives the number of data queries forced on a path and the resulting count from disjoint equal-mass bounds. The hypotheses about influences, disjoint coordinates and the distribution of transcripts are supplied by the paper. The acceptance file imports the proof at Lean 4.19.0.

```sh
nstack-extra lean -o "$build_dir/GreedyGate.olean" GreedyGate.lean
LEAN_PATH="$build_dir" nstack-extra lean GreedyAcceptance.lean
```

## Accumulated symmetry defects

`OrbitLearning.lean` shows that the number of disagreements under a composition of permutations preserving a finite sample is bounded by the sum of the individual disagreement counts. Its separate acceptance file checks a tight example and a noncommuting pair. The learning algorithm, normalization coupling and runtime analysis have written proofs in the joint-query paper.

```sh
nstack-extra lean -o "$build_dir/OrbitLearning.olean" OrbitLearning.lean
LEAN_PATH="$build_dir" nstack-extra lean OrbitAcceptance.lean
```

## Uniform lookup disagreement

AddressMask.lean counts how often a mask difference changes a label when an untouched selector ranges uniformly over its addresses. If t of M data positions changed, the disagreement count is t or M−t, multiplied by the common fiber size for encoded selectors. The equal-fiber hypothesis comes from matrix resilience in the written proof. The certificate does not formalize that linear-algebra argument, the address-only transformations or the full learner reduction.

    nstack-extra lean -o "$build_dir/AddressMask.olean" AddressMask.lean
    LEAN_PATH="$build_dir" nstack-extra lean AddressMaskAcceptance.lean

## Iterated not-all-equal

NAEPotential.lean checks the 27 fixed-point corners with lower-side weight 7/5. It proves the non-strict bound at 21/10, strictness off the center at 41/20, and the equality cases for 21/10. The imported acceptance module checks concrete values and prints axiom dependencies. The three corner theorems use no axioms. The interpolation, limiting, and leaf-count arguments are on paper.

    nstack-extra lean -o "$build_dir/NAEPotential.olean" NAEPotential.lean
    LEAN_PATH="$build_dir" nstack-extra lean NAEPotentialAcceptance.lean

## Addressing under coordinate identifications

DiagonalPanels.lean proves that a shallow addressing leaf retains enough unqueried data to force conditional error at least 1/4. The finite hypotheses account for fair unresolved bits and leaf masses. The aggregate bound is (1−s/(2N))/4. The separate acceptance file checks the zero-pin and tight counting cases. The matching and projection-coverage arguments are outside this Lean module.

    nstack-extra lean -o "$build_dir/DiagonalPanels.olean" DiagonalPanels.lean
    LEAN_PATH="$build_dir" nstack-extra lean DiagonalPanelsAcceptance.lean

## Budget growth across several levels

MacroBudget.lean proves finite iteration bounds for grouped splits: if allocations sum to at most the parent budget and continuing children have a common depth, their mass-weighted total shrinks whenever the size-slack factor is less than the number of cells at that depth. The integer-slack half-decay case suffices after rounding a constant upward. MacroBudgetAcceptance.lean checks two rounds and tight count examples. These lemmas do not implement a tolerant tester or formalize the full learning reduction.

    nstack-extra lean -o "$build_dir/MacroBudget.olean" MacroBudget.lean
    LEAN_PATH="$build_dir" nstack-extra lean MacroBudgetAcceptance.lean

## Decoding an index via disjoint parity blocks

IndexedLabels.lean proves that toggling one designated coordinate in selected blocks flips the indexed parity precisely when its label lies in that group. It also proves the finite disagreement count under a target-negating, sample-preserving pairing, including the missing-bit application. Its acceptance module tests a permuted finite mask sample and included/excluded labels. The complete learning, decoding complexity and clause-search statements are proved in the manuscript.

    nstack-extra lean -o "$build_dir/IndexedLabels.olean" IndexedLabels.lean
    LEAN_PATH="$build_dir" nstack-extra lean IndexedLabelsAcceptance.lean

## Overlapping search transcripts

Run `nstack-extra lean OverlapSoundness.lean` with the pinned toolchain. The theorems multiply local integer likelihood bounds, sum dominated weights over an event, and bound the abstention count after edge deletion by the three exception counts. The freezing lemma bounds finite pair disagreements for the coordinate sampler. The Fourier identities and sampling guarantee have written proofs. The cover gap, adaptive sampling construction, pigeonhole totality argument and fixed-parameter time bound are proved in the accompanying paper.

Run `nstack-extra lean RandomSplit.lean` to verify the finite mass comparison for random gate and payload splits. The comparisons of Fourier scores and the subtree concentration bound are proved in the influence-ranking paper.

Run `nstack-extra lean Lookahead.lean` for the integer squared-bias identity and its iteration over a completed fair walk. The linear-code masking, adaptive-tree comparison and hidden-address learner are proved in Section 6 of the influence-ranking paper.

Run `nstack-extra lean TolerantSpectrum.lean` for the integer-scaled soft-threshold identity and the four-bit optimal-depth recurrences (totals 48 and 56). The amortized XOR leaf-count formula and estimation guarantee are proved in the paper.

`AverageDepth.lean` proves the integer-scaled off-spine count and cost inequalities and the finite weighted truncation bound used in the excess-to-error analysis. The tree-to-mass identity, greedy counterexample, guard reduction, sampling guarantee and product-space bounds are proved in the manuscript and have no end-to-end Lean proof.

`Pinning.lean` verifies the four-line hit bound for two distinct points over the field of size two and a denominator inequality for the general second-moment argument. Covering, approximation, Fourier support, and the reduction are proved in the manuscript.

The three-probe section of `Pinning.lean` proves affine reconstruction on two blocks and the one-bit inner-product orthogonality identity. General rectangle discrepancy and the randomized learner are proved on paper.

`BlockBalance.lean` checks the four-bit bent-rail coefficients and every transversal fiber bias. It does not formalize the weighted extraction inequality or the general reduction.

The same file proves the general finite-round bound for a sequence of shrinking uncovered-edge counts and the numerical certificate ratio invariant at every NAE level. The connection from those inequalities to the learning model is proved in the paper.

`DegreeBackdoor.lean` checks the difference telescoping identity, the survival-factor inequality for a compatible leaf, the count of lightly pinned groups, and an integer leaf-risk inequality. The learner, approximate correction theorem, linear-algebraic reduction and asymptotic error-size curve have written proofs.

The `FourBit` namespace in `DegreeBackdoor.lean` computes the eligible root mask and both optimal leaf counts for truth-table word 1662. The tolerant color search and Reed–Muller soundness are outside this formalization.
