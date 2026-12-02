# Entry 25 · Eight six-level parties

**Partial results, 2 December 2026.** The existence of an unrestricted AME(8,6) remains unresolved in this investigation. An exact certificate would give a normalized tensor with reduced density matrix $I_{1296}/1296$ on each of the 70 four-site subsets, or exclude all complex tensors.

## Status check

The [open-problems index](https://lefttosolve.com/programs/Open%20Quantum%20Problems) lists the [specified problem](https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_6_open) as open. Its underlying [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/OpenQuantumProblems/%C2%AB35%C2%BB/) labels the exact parameter pair open and contains a proof placeholder. The supplied [September 2026 revision](https://arxiv.org/abs/2603.18193v3) rules out canonical graph states and, at local dimension six, all pure stabilizer states. The [composite-dimension stabilizer analysis](https://arxiv.org/abs/2605.05167) also studies a restricted class. A search for the exact parameters and eight-party six-level quantum MDS constructions found no verified resolution. The four-party, dimension-six [quantum officers construction](https://arxiv.org/abs/2104.05122) concerns a different tensor.

## Exact partial results

- [Explicit normalized tensor and verification](candidate.md). A bit–trit phase couples two weighted graph tensors. Exactly 28 of the 35 complementary pairs have perfect reductions. The remaining seven are rank deficient. The displayed example has nonstabilizer conditional qubit states. Dahbi already established the same count for a binary–ternary product tensor and proved optimality within that product family ([Proposition 4](https://arxiv.org/html/2605.05167v3)). The proof also identifies which controls a multiplicative repair of this construction must touch.
- [Product-basis support](support.md). Any solution has at least 1,656 nonzero amplitudes in **every** orthonormal product basis. The proof conditions on two sites and uses the impossibility of a pair of orthogonal Latin squares of order six. It applies to unrestricted complex phases.
- [Schmidt rank at least six](split_purity.md). For **every** local identification with a bit and a trit, the eight-bit reduced state of a solution has purity at most $3/16$. Exact rational primal and dual certificates establish the optimum of this two-copy relaxation. A [shorter independent bound](sector-purity.md) follows from the swap identity.
- [Conditional stabilizer obstructions](fibres.md). An odd-denominator probability distribution over pure qubit stabilizer fibres cannot work, even when the unsigned stabilizer varies. In the reverse decomposition, probabilities with denominators coprime to three cannot work for a single fixed qutrit stabilizer basis. General conditional states remain possible.
- [Copy-moment constraints](enumerator.md). Copy-pair contractions fix 54 of 57 three-copy permutation moments after symmetry reduction. A rational assignment to the other three passes ordinary positivity and [all 95 partial-transpose blocks](ppt_three.md). A [four-copy cyclic test](four_cycle.md) also admits an exact completion of these data.
- [Lean 4 verification](lean/README.md). The complex-matrix development proves normalization and the complementary partial-trace identity from a single scaled cut equation. The candidate audit checks 35 finite-field rank pairs and flat-phase normalization; the analytic coupling argument is in the construction note. The kernel also checks the $3/16$ dual bound from the 33 explicit row inequalities. Their quantum derivation is in the split-purity proof.

## Reproduction and remaining question

The [verification record](review.md) lists the reproduction commands and independent checks. Run the scripts from this directory with Python 3. The construction verifier uses finite-field arithmetic. The support script checks the preliminary integer-profile bound; the stronger bound follows from the disjoint-class proof. The copy-moment scripts use integer and rational arithmetic. See the linked Lean instructions for the pinned toolchain.

The construction still needs seven complementary pairs repaired without losing the 28 it already satisfies. A competing approach would certify infeasibility at a stronger level of the pure-state marginal hierarchy. Neither a sparse-support bound nor positivity of a finite relaxation decides the unrestricted problem.

Codex generated and checked research arguments and computational artifacts in this investigation. Separate fresh-context AI review checked the support and conditional-state arguments, the candidate, the split-purity certificate, and the three-copy calculations.
