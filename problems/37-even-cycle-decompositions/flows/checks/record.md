# Verification and credit

**Status.** This is a partial answer to [Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007), [Question 4 of Diko and Mazák](https://arxiv.org/html/2611.41240v1#S7). The order-90 conclusion requires the specified cut condition and either even order or an odd component after deleting a separating triple. The unrestricted problem remains open.

[Paper](../paper.pdf) · [Source archive](../arxiv.tar.gz) · [Checks](README.md) · [Lean 4](../lean/README.md)

## Argument and inputs

The four-flow theorem uses the cubic case of [Lai’s small-order theorem](https://doi.org/10.1002/jgt.3190190311). The proof first applies the splitting and contraction reductions. Its new step uses completions on one or two connected bags, counting odd vertices, with explicit compatible boundary colourings on the rest of the Petersen graph. The forced-star theorem then controls the equations left at a vertex after other groups have been split.

The application uses the [linear criterion and component count](../../splits/) on a minimal family for which the simultaneous map fails. The count uses incomparability and preservation of the span on deletion. Both properties hold by the proof of Lemma 4.1. In Proposition 6.2, the visits counted across different blocks are on disjoint branches outside the connecting subtree. The charge per group in Proposition 6.4 is used within a single block only.

The last step for the residual arrangements uses the [separating-triples theorem](https://github.com/nazeeh111/open-mathematics/tree/4d0fd7ac368a05bdb1de25c71ebb4278bce44e94/problems/37-even-cycle-decompositions/separators). The terminal graphs have at most 15 vertices. That paper gives the exhaustive input count, transition encoding, proof of coverage for the required sign classes, and replay instructions. Its separate C++ reader had already replayed the 229 certificate blocks. We rechecked the saved blocks against the input streams, digests and independent reader receipts. These cover 906,456 graph inputs, 3,954,672 rooted triangles, 15,269,781,040 odd switching classes and 342,198,387 routing words. The [manifest](../../separators/checks/coverage.txt) matched SHA-256 `e4eeb091ecd6fbec17b590254b9edf43d4a8432ef056a7227232f9b3763758f5`. Controls for omitted or duplicate graphs and missing, extra, reordered, oversized or insufficient witnesses were rejected. The new check reused the completed replay and did not repeat the underlying search.

## New checks

Four independent internal readings covered the four-flow theorem, the block argument, the forced equations and size bounds, and the residual case. After a session interruption a fresh reader completed the last review. An auxiliary marker on a closing edge that is cut again is now explicitly included in the tree construction. Separate tests included 20,685 branch comparisons under nested two-edge cuts, 1,024 smoothing choices, 38,085 simultaneous split combinations and all 5,120 choices of a next private split in each example.

The packaged [reader](replay.py) verified all 18 printed colour rows and the 141 required boundary assignments across four cases. It checked the two path templates, every turn, and all 32 simple even cycles, with each edge occurring exactly once in its own graph. Graph checks included 7,398 vertex-deletion tests and 1,640 six-unit flows. The reader rejected a modified edge colour, a changed turn and a repeated vertex. The two generated JSON certificates matched the checked files byte for byte. See [the certificate specification](README.md) for the cut argument and reproduction commands.

The [order-85 graph](witness/petersen-85.json) uses the earlier seven-vertex construction. The [order-86 example](witness/petersen-86.json) realizes the sharp even-order bound for failure of the two layers under the hypotheses. It has sixteen even cycles in the supplied partition. The impossibility of two layers follows from the analytic 2-factor obstruction in Theorem 7.1.

The extracted [Lean development](../lean/) compiled with warnings treated as errors in Lean 4.36.0. Lean’s `leanchecker` replayed the seven modules. Nanoda independently accepted the 58 audited theorems with their dependencies and an allowlist of the standard principles `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms. The formal results include the Petersen obstruction, colour extensions, incidence cancellation and numerical bounds. The structural graph proof and its cited inputs are only partially formalized.

The 25-member source archive includes a manifest of all other members. The PDF was compiled in three pdfLaTeX passes from the extracted archive with no warnings. All 21 rendered pages were inspected individually.

| File | SHA-256 |
|---|---|
| `paper.pdf` | `99dcb0e0ba2d38b5c4115fabe0ba625e0a5b9b90caa8041571e74512218802af` |
| `arxiv.tar.gz` | `56570af4fcca88d8b6e4821f2b282d36f2e90c8cf59db89a96ea4669ff23f787` |

## Contributions

Nazeeh Abdul-Hadi chose the question and directed the investigation. OpenAI Codex developed the arguments, examples, programs, Lean proofs and manuscript. Separate Codex reviewers reconstructed the proofs and carried out additional finite checks. The paper cites the earlier results used in the arguments. These are internal reviews. No external peer review or arXiv submission has taken place.
