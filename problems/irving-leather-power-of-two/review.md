# Independent review and replay

A fresh Codex reviewer (GPT-6.1 Sol), given the source artifacts without the lead's conversation, reviewed the counting proofs on 2 December 2026.

| Artifacts | Review result |
|---|---|
| [Splice](splice.md) and [recursive extension](recursive.md) | Reconstructed the schedule bijection, full backward support, bottom-pair alignment, and the four-factor bound. Checked arbitrary middle cycles by pairing their opposite-half men and enlarging the set of admissible selections. Found no proof gap. |
| [Paired boundary extension](paired-boundary.md) and [enumerator](schedules/paired.cpp) | Checked the three-hierarchy mixture inequalities and their propagation, including full support of every complete Latin history. Read the transfer code and reproduced the output on 24,576 normalized paths. |
| [Residual rotation argument](upper.md) and [integer calculation](upper-rotations.py) | Checked the elimination order in the residual segment, the complementary triples at size six, and the common-neighbor and clique accounting. Reproduced the four-person bound vector and all ten reported ceilings. |

The reviewer independently compared direct blocking-pair counts with nested-cycle counts for three round orders each at sizes four and eight, checked the canonical boundary recursion through size eight, and enumerated all leaf permutations through size four. The finite boundary script checks numerical instances. The all-level rearrangement and recursive integration rely on the written proofs. The [Lean record](lean/README.md) identifies the specific declarations checked by the kernel.

Local Stack+ review packet IDs were `252764be208c1b2f038fd619bbbe3e388c4b460b38360ed2070106b1a0afddf1` for the two counting proofs and `a790a436f321339fda6ce206b28961c3932d106de18ca17cecc2d873c043aa22` for the finite extensions and rotation bound. The files linked here contain the public arguments and replay source. The review concerns the restricted results.
