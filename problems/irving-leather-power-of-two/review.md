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
