# Entry 25 · Eight six-level parties

**Partial results, 2 December 2026.** The existence of an unrestricted AME(8,6) remains unresolved in this investigation. An exact certificate would give a normalized tensor with reduced density matrix $I_{1296}/1296$ on each of the 70 four-site subsets, or exclude all complex tensors.

## Status check

The [open-problems index](https://lefttosolve.com/programs/Open%20Quantum%20Problems) lists the [specified problem](https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_6_open) as open. Its underlying [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/OpenQuantumProblems/%C2%AB35%C2%BB/) labels the exact parameter pair open and contains a proof placeholder. The supplied [September 2026 revision](https://arxiv.org/abs/2603.18193v3) rules out canonical graph states and, at local dimension six, all pure stabilizer states. The [composite-dimension stabilizer analysis](https://arxiv.org/abs/2605.05167) also studies a restricted class. A search for the exact parameters and eight-party six-level quantum MDS constructions found no verified resolution. The November 2026 [composite-dimension results](https://arxiv.org/abs/2612.00509) leave the eight-party, six-level case open. The four-party, dimension-six [quantum officers construction](https://arxiv.org/abs/2104.05122) concerns a different tensor.

## Seven-party extensions

The [extension test](seed-extension.md) excludes the published seven-party seed and gives an analytic overlap bound of 3/4 for Steane-supported postselections. In every product basis, at least 28 four-site reductions of each branch have [squared coherence at least 1/15552](seed-diagonal.md). A [different seed](seed_closure.md) admits exactly two compatible code dimensions. A [four-tensor ring](ring_transfer.md) has two cuts of Schmidt rank 36.

A [sparse construction test](sparse-fibres.md) reduces balanced cuts with at most two occupied entries per row to integer phase equations and excludes additive components.

[Postselection on the nine-party AME](nine_projection.md) fails on every site even with additional local filters. The [catalogue test](nine_catalogue.md) gives the same obstruction for all 213 nine-site records and all three reported continuous families. The [multiplicity obstruction](fibres.md#a-multiplicity-obstruction-with-arbitrary-bit-amplitudes) also excludes its direct eight-party quadratic analogue with arbitrary bit amplitudes.

The [order-three symmetry test](ternary_bias.md) bounds independent diagonal ternary checks by three. A [rank-six qutrit stabilizer construction](trit_six.md) gives explicit equations for a candidate with noncommuting local factors.

## Six-site compatibility

[An unrestricted projector criterion](marginal-compatibility.md) reconstructs the full state from compatible five-site marginals. It needs 35 projectors, 21 scalar saturation tests and the specified partial traces. Each five-site marginal also requires at least one bit of mutual information between its bit and trit sectors in every local splitting.

## Two-site measurement and purification

Every [two-site outcome](two-site-outcomes.md) obeys a Schmidt-spectrum bound across the remaining triples. A [five-site state](flag_extension.md) built from the known four-party AME has flat four-site marginals but no purification to AME(8,6). The [two-encoder test](flag_glue.md) examines the role of the logical coupling.

## Exact partial results

- The [rank-six ternary candidate](trit-candidate.md) has full Schmidt rank on every balanced cut and all 70 purities strictly between $1/1296$ and $1/852$.

- [Explicit normalized tensor and verification](candidate.md). A bit–trit phase couples two weighted graph tensors. Exactly 28 of the 35 complementary pairs have perfect reductions. The remaining seven are rank deficient. The displayed example has nonstabilizer conditional qubit states. Dahbi already established the same count for a binary–ternary product tensor and proved optimality within that product family ([Proposition 4](https://arxiv.org/html/2605.05167v3)). The proof also identifies which controls a multiplicative repair of this construction must touch.
- [Product parity symmetries](biased-parity.md). Any non-scalar product of local Hermitian involutions fixing a solution up to sign must have at least five traceless factors. Even when local factors anticommute, [at most five independent projective product involutions](binary-symmetries.md) can generate an elementary abelian group. In any product basis the support satisfies at most two independent local binary parity checks. This excludes [antisymmetric projections of virtual qubit stabilizer parents](wedge.md).
- [Phase interaction tests](homogeneous-phase.md). No symmetric complex phase table repeated on a signed simple graph can solve the cut equations. A [separate obstruction](ternary-edges.md) allows independent cube-root Hadamard tables on every edge. Even one perfect cut in a flat real sign construction requires [interactions involving at least four sites](wedge-hadamard.md). A [quartic construction](wedge_search.md) attains eight perfect cut pairs.
- [Reduction from seven levels](seven-projection.md). Orthogonal projection of any AME(8,7) fails on every balanced cut. For the extended Reed–Solomon parent, four coordinate-aligned kernels are impossible even with general filters, and a determinant condition excludes almost every complex kernel tuple under arbitrary postfiltering.
- [Explicit five-symmetry tensor](five_near.md). Every four-site purity is below $1/832$ and every balanced cut has [Schmidt rank 1,296](five_ranks.md). All 35 cut pairs have positive excess above $1/1296$. The [isometry search](five_opt.md) supplies the numerical starting point for the exact coefficients.
- [Necessary conditions on the rank-five isometry](five-channels.md). Any individual erased trit is correctable; each erased pair reveals information about at most one logical qubit. Four hundred logical stabilizer rays must have nonstabilizer images. A [classification check](five-catalogue.md) excludes a ternary rank-eight projector built from at most three stabilizer bases. Both [the split-site](five_lp.md) and [the logical-site two-copy tests](five_fourier.md) admit rational witnesses.
- [Uniform purity bound for an explicit state](bell-exact.md). The normalized tensor has purity strictly below $1/800$ on every four-site marginal and [full Schmidt rank](bell_rank.md) on every balanced cut. Exactly three complementary pairs attain $1/1296$. The remaining positive residuals are certified by integer arithmetic.
- [Bell-pair phase construction](bell_constraints.md). The exact cut equations permit a 28-cut reference. [Local rigidity](bell-deformations.md) excludes every nearby rephasing with 23 or more perfect cut pairs, modulo global phase. The [logical moment calculation](bell_moment.md) tests one proposed two-copy certificate. The [conditional Pauli-orbit test](pauli-orbits.md) rules out arbitrary ternary reference phases with binary-controlled linear characters.
- [Product-basis support](support.md). Any solution has at least 1,656 nonzero amplitudes in **every** orthonormal product basis. The proof conditions on two sites and uses the impossibility of a pair of orthogonal Latin squares of order six. In any such basis the largest 1,296 squared amplitudes sum to at most 67/72.
- [Schmidt rank at least six](split_purity.md). For **every** local identification with a bit and a trit, the eight-bit reduced state of a solution has purity at most $3/16$. Exact rational primal and dual certificates establish the optimum of this two-copy relaxation. A [shorter independent bound](sector-purity.md) follows from the swap identity. The [rank-dependent tests](rank_filter.md) remain feasible at rank six.
- [Conditional stabilizer obstructions](fibres.md). An odd-denominator probability distribution over pure qubit stabilizer fibres cannot work, even when the unsigned stabilizer varies. In the reverse decomposition, probabilities with denominators coprime to three cannot work for a single fixed qutrit stabilizer basis. General conditional states remain possible.
- [Copy-moment constraints](enumerator.md). Copy-pair contractions fix 54 of 57 three-copy permutation moments after symmetry reduction. A rational assignment to the other three passes ordinary positivity and [all 95 partial-transpose blocks](ppt_three.md). A [four-copy cyclic test](four_cycle.md) also admits an exact completion of these data.
- [Lean 4 verification](lean/README.md). The complex-matrix development proves normalization and the complementary partial-trace identity from a single scaled cut equation. The candidate audit checks 35 finite-field rank pairs and flat-phase normalization; the analytic coupling argument is in the construction note. The kernel also checks the $3/16$ dual bound from the 33 explicit row inequalities. Their quantum derivation is in the split-purity proof.

## Reproduction and remaining question

The [verification record](review.md) lists the reproduction commands and independent checks. Run the scripts from this directory with Python 3. The construction verifier uses finite-field arithmetic. The support script checks the preliminary integer-profile bound; the stronger bound follows from the disjoint-class proof. The copy-moment scripts use integer and rational arithmetic. See the linked Lean instructions for the pinned toolchain.

The construction still needs seven complementary pairs repaired without losing the 28 it already satisfies. A competing approach would certify infeasibility at a stronger level of the pure-state marginal hierarchy. Neither a sparse-support bound nor positivity of a finite relaxation decides the unrestricted problem.

Codex generated and checked research arguments and computational artifacts in this investigation. Separate fresh-context AI review checked the support and conditional-state arguments, the candidate, the split-purity certificate, and the three-copy calculations. For the Bell support it also checked the cut rigidity, purity-certificate scaling and conditional-orbit test.
