# Independent review and replay

A fresh Codex reviewer (GPT-6.1 Sol), given the source artifacts without the lead's conversation, reviewed the counting proofs on 2 December 2026.

| Artifacts | Review result |
|---|---|
| [Splice](splice.md) and [recursive extension](recursive.md) | Reconstructed the schedule bijection, full backward support, bottom-pair alignment, and the four-factor bound. Checked arbitrary middle cycles by pairing their opposite-half men and enlarging the set of admissible selections. Found no proof gap. |
| [Paired boundary extension](paired-boundary.md) and [enumerator](schedules/paired.cpp) | Checked the three-hierarchy mixture inequalities and their propagation, including full support of every complete Latin history. Read the transfer code and reproduced the output on 24,576 normalized paths. |
| [Residual rotation argument](upper.md) and [integer calculation](upper-rotations.py) | Checked the elimination order in the residual segment, the complementary triples at size six, and the common-neighbor and clique accounting. Reproduced the four-person bound vector and all ten reported ceilings. |

The reviewer independently compared direct blocking-pair counts with nested-cycle counts for three round orders each at sizes four and eight, checked the canonical boundary recursion through size eight, and enumerated all leaf permutations through size four. The finite boundary script checks numerical instances. The all-level rearrangement and recursive integration rely on the written proofs. The [Lean record](lean/README.md) identifies the specific declarations checked by the kernel.

Local Stack+ review packet IDs were `252764be208c1b2f038fd619bbbe3e388c4b460b38360ed2070106b1a0afddf1` for the two counting proofs and `a790a436f321339fda6ce206b28961c3932d106de18ca17cecc2d873c043aa22` for the finite extensions and rotation bound. The files linked here contain the public arguments and replay source. The review concerns the restricted results.

## Further order-eight results

A separate review checked the [Latin enumeration](latin-half.md) against packet `44b415460c294fbd0b47645ab59b7a20aec0176dbe95d7e2e475e8efde6d9d24`. It examined graph isomorphism, ordered factorizations, reversal of the second half, componentwise upper bounds, dominance pruning, and arithmetic widths. The reviewer reran the automorphism and population audit. The lead separately rebuilt and reran the C++ enumeration on all 194 graph representatives and obtained byte-identical results, with 13,556,988 endpoint pairs and 13,856 exact refinements.

The [quadrant argument](quadrant-cut.md) was independently reviewed against packet `3a2dc4f8338e4f8d52e454d12104ed9fc7a853d9caf07b6ff6fa7ceb83cea62f`. The reviewer checked compatible-cycle injectivity, the doubled-pair constraint, the one-way chain transfer and the five-size upper bound, and reproduced all 96 oriented near-extremal quadrant deletion signatures. These are reviews of restricted results.

The [unrestricted threshold encoding](history-decision.md) was reviewed against packet `adcc5324253e23b52ad09681189877337b362558192955acd80cfcbf106d62fd`. The reviewer checked the histories in both directions, endpoint augmentation, chord splitting, symmetry and exact capped arithmetic. Independent strengthened controls returned SAT for (n,K)=(1,1),(4,10) and UNSAT for (4,11). These controls do not decide the order-eight threshold.

The [size-sixteen catalog argument](splice-catalog.md) and [covered-round reduction](common-rounds.md) were reviewed in packet `402378c406a2e1e5d7b5bb8ae83ee8e033143a1b304b0f8f128de08f3c0eaa12`. Independent replay before adding the 38 high-count class representatives found the same 1,704 vectors, four undominated vectors, and ceiling of 195,472. Adding those representatives left all three figures unchanged.

A later review checked the five middle permutation types, the schedule equivalence codes and every one of the [38 high-count representatives](latin-maximizers.md) by direct matching enumeration. It verified the rectangular sizes and binomial bounds in the [two-group argument](quadrant-cut.md) and compared the implication-based group test with exhaustive choices on 100 order-four profiles. Packet `7497c2b51a8c7b02232994d80b0d6e52a3af877cd3b1fdbb9d064784384a2c92`.

## Unrestricted rotation bound

Independent review of packet `e2098a09fdc266764f3725d2603a2f8f7bda01d38c9c4f187fbba3a7f0771eff` reproduced every baseline budget bound, including the unrestricted ceiling 394 and 265 at 51 stable pairs. The replay covered 483 width-three chain compositions, 13,163,950 search nodes, 682 two-unit prefix summaries and all six induction passes. A separate compilation reproduced the critical six-person ceiling of 38. The review checked convex intervals, closure of comparisons and denials, live-set restrictions, costs, and the use of smaller budgets in the induction. The small-order bounds and the published finite-degree theorem remain cited inputs.

The one-shore calculations were also independently reviewed. Packet `99040b6bf9dfddff93fd5f9fc543a469820f3cdd73595dcbe71b763202974af7` covers one exceptional XOR man, unrestricted women, and rank synchronization. Packets `274d2229e0c526caf00f737d2ef53f6206caa8d39009cc8bf1c3fb8657b671a4` and `f0647fd1703ea569fa4a984f30eef32fef4aff033255c36607d32370836f6529` cover the forest proof and its exceptions. Independent controls covered the Fibonacci construction through nine and reproduced the six-person optimum of 17.

## Unrestricted order-eight upper bounds

An independent computational review reproduced the 348 missing-factor bound, the 316 balanced-cut bound and the 311 first-rotation bound. For 316 the review checked the forced-subset inequalities, proper-support chain caps, cost balance and inheritance of the tail bound. The C++ chain search reproduced all internal width caps. For 311 the reviewer built both executables separately, ran the rounded six-person cost calculation and matched every output row. In particular that replay gave 255 at 57 stable pairs and 268 at 58. A separate check covered all 19,176 triple and opposite-cell cases in the prefix-cost estimate. The independent cost verifier replayed the frontiers at multiples of four. The all-integer-cost and width-252 tables have their own replay instructions. Independent direct blocking-pair enumeration also recovered exactly the 268 distinct matchings listed in the canonical profile. This is computational review using a separate Codex agent. The unrestricted conjecture remains open.

[Balanced cut](balanced-four.md) · [First rotation](refined-four.md) · [Canonical rankings and matching list](schedules/best.json).

The full-cut lattice and the sharp 25-cut theorem were checked independently, including the equality characterization via an ordinal sum of three four-vertex incomparability components. The unique-cut replay separates the width-four joins (at most 242) and the no-cut width-three bound (252). The latter replay closed all 390 chain triples. The four-man shift calculation, incidence-chain meet proof, and 25-ideal kernel lemma have separate replay instructions. [Full-cut proof](maximum-cuts.md) · [Unique-cut check](unique-cut.md) · [Lean scope](lean/README.md).
