# Lean verification of the cubic case

[Main statements](Cubic.lean) · [Expanded sums](Acceptance.lean) · [Examples](Examples.lean) · [Verification record](verification.txt) · [Paper](../paper.pdf)

The entry point is `Cubic.biclique_max`. For any finite vertex and spin types, every finite simple cubic graph and every entrywise nonnegative real symmetric interaction with one positive eigenvalue counted with multiplicity, it gives

$$
Z(G,H)^6 \le Z(K_{3,3},H)^{|V(G)|}.
$$

Over the reals, `H.IsHermitian` means symmetry. The cardinality condition filters the full family `hs.eigenvalues` indexed by the spin type. Repeated positive eigenvalues contribute multiple indices. The interaction may have zeros, zero rows, and a nontrivial kernel. No connectedness or positive vertex count is imposed. The real-valued inequality uses ordinary finite sums and natural powers, including for the empty graph.

## Scope

| Declaration | Result |
| --- | --- |
| `Cubic.biclique_max` | Theorem 1.1, sixth-power comparison |
| `Cubic.mathlib_bound` | Both sides use the same sum over unordered edges with Mathlib’s `completeBipartiteGraph` on the right |
| `Cubic.unordered_bound` | Same comparison using Mathlib's `SimpleGraph.edgeFinset` and an explicit sum over the two classes of three spins |
| `Cubic.triangle_bound` | Strict per-triangle factor when the rank exceeds one |
| `Cubic.stability_bound` | Theorem 1.2, a strict factor per vertex outside a $K_{3,3}$ component |
| `Cubic.equality_iff` | Equality holds exactly when the rank is one or every vertex lies in a $K_{3,3}$ component |
| `Cubic.kappa_bounds` | Theorem 1.3, attainment of the variational maximum and $1\le\kappa(H)\le16$, with $\kappa(H)=1$ exactly at rank one |
| `Cubic.quantitative_bound` | The explicit factor $\kappa(H)^{-1/2^{30}}$ per vertex outside the maximizing components |
| `Cubic.rate_converse` | Any nonnegative factor that works even for the cube is at least $\kappa(H)^{-7/48}$ |
| `Cubic.Irregular.inertia` | The scaled matrix $M=2^{17}H_{1/2}$ has one positive, two negative and three zero eigenvalues |
| `Cubic.Irregular.real_reversal` | Strict reversal of the degree-dependent product for $M$ |
| `Cubic.Irregular.normalized_graph` | Exact signed expansion for all $t$, retaining the original vertex degrees |
| `Cubic.Irregular.sign_change` | Negative trace for the three original laws and nonnegative trace at every common degree |
| `Cubic.Irregular.trace_nonnegative` | For arbitrary finite vectors, two coincident laws suffice for a nonnegative trace |
| `Cubic.paper_admissible` | Theorem 4.3, the variable-measure induction with the explicit constant in (3.5) |
| `Cubic.of_orthogonal` | The main inequality with an explicit orthogonal diagonalization as input |

In the two existence statements the constants are chosen before quantification over vertex types and graphs. [PackingDefs](Cubic/PackingDefs.lean) defines membership in a complete bipartite component using two disjoint three-element sets which are each other's full neighbourhoods. [Triangles](Cubic/Triangles.lean) counts three-element sets spanning triangles. No division by the order of the graph is required.

The comparison is specific to degree three. The formal proofs do not use a comparison with the bipartite double cover. The [six-spin irregular obstruction](Cubic/Irregular.lean) is a separate verification of the earlier work of Kripner, Rozhoň, Šámal, Šindelář and Zámečník. The exact reversal and inertia statements concern $M=2^{17}H_{1/2}$. Positive scaling preserves inertia and contributes the same factor to both sides of the comparison. The asymptotic argument for sufficiently small positive $t$ is in the paper. The [independent finite tests](../checks/README.md) in Python are outside the formal proof.

## Replay

Lean is pinned by [lean-toolchain](lean-toolchain) to v4.19.0. [lake-manifest.json](lake-manifest.json) pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the supporting packages. In this directory, with Git, Lean via elan and Python 3.11 or later, run

```sh
lake exe cache get
python3 -B verify.py
```

The usual Lake build of the main library is `lake build Cubic`. For the consumer checks, irregular example and kernel replay use `verify.py`. If a Mathlib binary cache is unavailable, building the pinned dependencies from source also works. The verifier can reuse an existing directory of built Lake dependencies via `--packages PATH`. The optional `--jobs N` controls the number of simultaneous Lean processes during the project rebuild, with one by default.

[verify.py](verify.py) checks the dependency Git revisions, tracked Lean sources and toolchain version. It compiles the full import graph of [Acceptance.lean](Acceptance.lean) in a new object directory with warnings treated as errors by default. Only that directory and the pinned dependency libraries are put on the Lean import path. The verifier compiles a fixed copy of the project inputs, checks each source before and after compilation, and compares the source digest before and after the run. Use `--output PATH` to choose a new object directory, otherwise it creates one under `.lake`.

[Replay.lean](Replay.lean) imports the result, constructs a second environment containing just the external imports, then calls Lean’s kernel replay on the project declarations. It checks that the target theorems were present, rejects project axioms, verifies the presence of every replayed declaration and collects transitive axioms over all theorems. Before replay it checks the declaration names with private prefixes removed. Multiple imports can generate the same equation theorem. The verifier accepts a repeated name only for theorem entries with identical level parameters, types and proof terms. It allows only `propext`, `Classical.choice`, and `Quot.sound`. The runner rejects any project declaration marked unsafe or partial. Mathematical values are declared noncomputable so that Lean need not emit runtime specialization helpers. The tests still use kernel reduction. This uses Lean’s own kernel for a second pass. By default it trusts the compiled dependency libraries already present. Checking their Git revisions and source files alone cannot establish how those objects were built.

To resume an interrupted project compilation, replace `--output PATH` with `--resume PATH` for the same directory. When no output path was specified, use the directory printed after `Fresh output`. Keep the other inputs, including `--rebuild-deps` if used, unchanged. The verifier compares the source digest, toolchain, import paths and hashes of all completed modules. An interrupted module without a completed checkpoint is rebuilt. The entire kernel replay runs again. Only reuse a trusted local directory. Keep the sources, toolchain and libraries unchanged throughout a run and across restarts. No other process should write to the output directory. For a fresh check omit `--resume`.

For an independent build of the Lean package sources, start with the pinned package checkouts and use a fresh directory.

```sh
python3 -B verify.py --rebuild-deps .lake/rebuilt-dependencies --jobs 3
```

[ReadImports.lean](ReadImports.lean) reads the import headers with Lean’s parser. [source_build.py](source_build.py) uses the tracked package sources to rebuild the imports outside the toolchain. Each Lean process sees just that new object tree and the toolchain libraries. The pinned ProofWidgets checkout also needs its normal JavaScript resources, available with the package cache. This longer check records source and object hashes, the Lean version and installation prefix, the compiler options and a digest of the dependency builder. Repeating the same command in a trusted local build directory checks the hashes before reusing completed dependencies. For a check independent of past build data, choose an empty directory.

A smaller run, `python3 -B verify.py --basis`, checks the import closure of [Examples.lean](Examples.lean). This includes the combinatorics, analysis, explicit diagonalization, quantitative estimate, cube converse and the integer and real comparisons for the irregular example. It omits four modules, `Cubic.Norm`, `Cubic`, `Cubic.Irregular` and `Acceptance`. These specialize the orthogonal formulation to Mathlib's spectral theorem, finish the inertia calculation and check the public statements.

[Acceptance.lean](Acceptance.lean) fixes the types of the main inequality, the two graph-independent improvements and the equality criterion. It also expands the variational set, tests both rate exponents, checks strict inequalities in opposite directions for the same six-spin interaction on the irregular graph and cube, verifies the empty graph, and fixes the coefficient in (3.1), the formula (3.5) and the hypotheses for the variable-measure bound. [Examples.lean](Examples.lean) checks a singular interaction with a zero row on the cube, a rank-one interaction on the triangular prism, the diamond and four-vertex reductions, and the existence of a nonempty stability plan on the cube. A negative control computes both partition sums for the two-spin identity on $K_4$ and $K_{3,3}$. They are both two, which would give the false conclusion $64\le16$ without the inertia restriction.

## Correspondence with the proof

1. [Graph](Cubic/Graph.lean) uses one ordered pair for each edge. The predicate `Simple` excludes loops and the reverse copy. [FiniteGraph](Cubic/FiniteGraph.lean) converts any vertex numbering into this representation. [Unordered](Cubic/Unordered.lean) proves equality with the sum over unordered edges, while [BicGraph](Cubic/BicGraph.lean) proves the benchmark is the same partition function on the explicit graph $K_{3,3}$.
2. [Norm](Cubic/Norm.lean) and [Diagonal](Cubic/Diagonal.lean) supply [NormCore](Cubic/NormCore.lean) with the one-positive diagonal representation. [NormVariational](Cubic/NormVariational.lean) uses a supporting linear functional at the maximizer. Spins with zero weight remain in the type, so none of the trace estimates need division by their masses. [NormScale](Cubic/NormScale.lean) and [NormTransport](Cubic/NormTransport.lean) show the common scalar cancels.
3. [LowerBasic](Cubic/LowerBasic.lean) proves the lower bound on $K$. [Spec](Cubic/Spec.lean) proves the mean wheel bound with the paper’s coefficient $1+22/(3\sqrt3)$. The proof uses $s^{1/4}$ in the trace estimates, with Cauchy–Schwarz interpolation in [SpecMoment](Cubic/SpecMoment.lean). [Strict](Cubic/Strict.lean) and [Eta](Cubic/Eta.lean) derive the strict inequality when the kernel varies on positive-mass spins. Choosing a wheel exponent gives exactly the maximum of the two terms in (3.5).
4. [Local](Cubic/Local.lean) proves the finite-measure form of the path estimate of Sah, Sawhney, Stoner and Zhao. [Induction](Cubic/Induction.lean) uses [Single](Cubic/Single.lean), [SpecFour](Cubic/SpecFour.lean) and [SpecPair](Cubic/SpecPair.lean) for the three reductions. The number of edges decreases. Isolated vertices retain their mass. [Realization](Cubic/Realization.lean) supplies all local inequalities for the actual biclique powers.
5. [Joint](Cubic/Joint.lean) and [Affinity](Cubic/Affinity.lean) prove that the two same-side spins are dependent when the normalized kernel varies on positive-mass spins and that $0<\rho<1$. [Group](Cubic/Group.lean), [First](Cubic/First.lean), [Exposure](Cubic/Exposure.lean) and [Second](Cubic/Second.lean) obtain the local loss. [Packing](Cubic/Packing.lean) proves the count $u(G)\le138\tau(G)+188m$ in Section 5.3, using two radius-five balls per selected pair. [Plan](Cubic/Plan.lean) iterates the estimate. [Union](Cubic/Union.lean) factors out complete bipartite components and [Factor](Cubic/Factor.lean) gives rank-one equality.
6. [RateScale](Cubic/RateScale.lean) identifies the exact variational maximum $c(H)$ and normalized benchmark $\kappa(H)$. [RateSignal](Cubic/RateSignal.lean) transfers the fourth moment through a weight that may vanish. [RateInner](Cubic/RateInner.lean) and [RateHellinger](Cubic/RateHellinger.lean) prove the quantitative dependence estimate. [RateEta](Cubic/RateEta.lean) and [RateUpper](Cubic/RateUpper.lean) combine the losses. [RateCubeGraph](Cubic/RateCubeGraph.lean), [RateSquare](Cubic/RateSquare.lean) and [RateConverse](Cubic/RateConverse.lean) expand the cube and prove the lower bound on any uniform factor.
7. [IrregularData](Cubic/IrregularData.lean) checks all entries against the signed vectors, and checks simplicity, degrees and divisibility by each degree product. [IrregularForm](Cubic/IrregularForm.lean) supplies a three-dimensional factorization, a nonsingular compression and uniqueness of a positive spectral direction. [IrregularRank](Cubic/IrregularRank.lean) makes the rank and counts exact. [IrregularValues](Cubic/IrregularValues.lean) and [IrregularSum](Cubic/IrregularSum.lean) verify the integer arithmetic and its correspondence to the partition sums, including the scaled excess in $[2008,2009)$. [IrregularProduct](Cubic/IrregularProduct.lean) restores the real exponents.
8. [IrregularLeaves](Cubic/IrregularLeaves.lean) sums out the leaves in a general signed model. [IrregularLaws](Cubic/IrregularLaws.lean) and [IrregularTrace](Cubic/IrregularTrace.lean) identify the triangle term and prove its nonnegativity for any two coincident laws. [IrregularInput](Cubic/IrregularInput.lean) identifies the scaled integer interaction and calculates the three second moments. [IrregularMechanism](Cubic/IrregularMechanism.lean) restores the probability denominators and proves the sign change and the exact normalized formula for every $t$.

The formalization and its tests were developed with substantial generative AI assistance. See the [result and contributions](../README.md) for authorship, prior work and the scope of the preprint.
