# Verification and credit

[Prescribed pairings and four-edge cuts in even-cycle decompositions of quartic graphs](../paper.pdf) is a partial result on [Markström’s question as stated by Diko and Mazák](https://arxiv.org/html/2611.41240v1#S7). The general question is open. Work on this investigation is paused. Section 7 records the limits of the results.

[Source archive](../arxiv.tar.gz) · [Verification instructions](README.md) · [Lean coverage](../lean/README.md) · [Previous results](../../README.md)

## Mathematical audit

Seven bounded, independent internal reviews covered the affine criterion, the local theorem, the contraction and two-copy construction, the gluing arguments, the family and its example, the component appendix and the integration of the paper. The last two readers reviewed the consolidated text separately. The matching theorem and results explicitly cited from earlier papers are inputs. The checks are internal and the paper has had no external peer review.

* The extension in Section 2 is of the restriction of the weight functional to the minimizing subspace. The whole original space need not be contained in the space on which the extension is defined. The parity conclusion in Lemma 2.3 assumes failure of the affine problem. A six-site check shows why that condition matters.
* The same packing hypothesis governs both parity conclusions in Theorem 3.1. The component count in Appendix B requires triangle-freeness only after the specified vertex is removed.
* The contraction proof allows two-edge cycles in auxiliary multigraphs. Removing one end from such a cycle leaves a path of length zero. The smoothing of the complete graph on five vertices gives a discriminating test.
* The proof of the signed tree application excludes triangles before applying the girth argument. Proposition 5.5 locates the unbounded packing in the assembled graphs.
* The proof uses the [linear matroid matching formula](https://lovasz.web.elte.hu/morepapers/singular.pdf) in Theorem 4 and its extension to every field immediately following the display. The [original article](https://doi.org/10.1016/j.disc.2011.12.007) was checked by bibliographic metadata and the question was checked directly in the cited arXiv version. The six cited project manuscripts were checked against the GitHub file objects at the exact revisions in the bibliography.

## Replay

The proof of the new local theorem is analytic. The finite examples and small instances test the steps, and do not extrapolate any census. See [the encoding and checks](README.md).

| Check | Result |
|---|---|
| [Radical test](spaces.py) and [two lists](lists.py) | Four- and six-site radical tests passed. The additional examples covered 64 functional and coset pairs. |
| [Component costs](payments.py) | All 22 positive parameter cases passed. The self-dual space counts were 1, 3, 15 and 135, the last with a specified four-position indicator. |
| [Weights off the chosen vertex](local.py) | All three pairings were available in all 128 and 1,024 switching classes of the two examples. |
| [Kernel lifts and gluing](cuts.py) | All 40 kernel lifts and 112 gluings passed. [Independent incidence pairing](turns.py) agreed on the five-vertex test, all 128 even-total weights of its smoothing and the nine terminal routings. |
| [Possible responses](tables.py) | 227 abstract responses gave 51,529 ordered pairs. All 20 pairs without a guaranteed join met the necessary conditions. The test does not assume realizability. |
| [Construction](construct.py) and [replay](replay.py) and [independent reconstruction](contacts.py) | The 376-vertex graph is simple, triangle-free and quartic. Single-deletion articulation tests and direct connectivity tests after all 70,500 vertex-pair deletions passed. The readers checked all eight disjoint four-edge shores and every edge of the partition. Five damaged certificates were rejected. |

The [positive certificate](cycles.json) has 96 four-cycles, 24 six-cycles, six eight-cycles, eight fourteen-cycles and one cycle of length 64. These use all 752 edges exactly once. Its SHA-256 is `b404b573ceb106f2329143def608e786f477169e140a610176be63ebae839ceb`.

## Formal and publication checks

Lean 4.36.0 compiled nine modules including the three shared dependencies and the inspection module, with warnings treated as errors. Lean’s `leanchecker` replayed all nine. The independent Nanoda kernel accepted the exports of all 48 named results and dependencies. Fourteen results use no axioms. The remaining axiom lists contain only standard principles from `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms. The [formal coverage](../lean/README.md) includes the passage from the radical test to simple cycle partitions with the prescribed pairing. It stops short of the full graph theorems.

The source bundle contains 36 members including a SHA-256 manifest of the other 35. Each extracted entry matched its input. Three pdfLaTeX passes on the extraction gave a clean final log. All 30 pages of the resulting PDF were rendered and visually inspected, including both appendices and the references. A [fresh GitHub checkout of the paper](https://github.com/nazeeh111/open-mathematics/tree/c378f1b30a483c87bea18c61acd16cac72b9f4be/problems/37-even-cycle-decompositions/transitions) reproduced the PDF and compressed source archive byte for byte, with no shared Git objects. All 105 internal cross-references and 40 citation occurrences resolved.

| File | SHA-256 |
|---|---|
| `paper.pdf` | `6505ed175205ac67a41f9c15ca20e9a8c9ad89ad780ea61b681e26b05711aa33` |
| `arxiv.tar.gz` | `637a431d8e7a78b44b001c53e478147c8eede5dfb9b81190f7959c4fbd81826d` |

## Contributions

Nazeeh Abdul-Hadi selected the problem and directed the investigation. OpenAI Codex developed the mathematical arguments, example, software, partial Lean proofs and manuscript. Separate Codex reviewers independently reconstructed the arguments and wrote the auxiliary checks for the lists, component payments, local cases, contractions, response tables and contact graphs. The paper identifies the results taken from earlier work. This is a research manuscript. It has not been submitted to arXiv.
