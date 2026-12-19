# Verification record and credit

This paper gives a partial answer to [Markström’s question](https://arxiv.org/html/2611.41240v1#S7). The [manuscript](../paper.pdf) proves an interpolation formula and applies it to a class of graphs [assembled from quartic pieces](../assembly.tex). The proof does not put every graph in the question in this class. The unrestricted problem remains open.

## Main checks

* One proof review reconstructed the interpolation and specialization arguments, including the projection on each affine slice, the case of zero sites and the grouping at vanishing denominators. The text now specifies the degree bound after affine substitution. An independent calculation over the field of order eight tested 2,200 finite cases.
* A separate review of the graph argument caught an overstatement in the bypass proof. A zero coefficient allows all four edges at a prescribed vertex on one side. A cycle in that side can have a nonzero local pair, as in the doubled triangle with one mark in each parallel pair. The proof now uses only the vanishing of the alternating product at a zero coefficient. At a nonzero coefficient the side has degree two and the cycle must use its entire pair. The review also checked the contraction argument, the inactive contacts and the parity correction. Both were internal reviews in fresh contexts.
* [The finite tests](README.md) use the field of order four and enumerate the translates for all binary Lagrangian spaces through dimension three. There are 1,828 generic and 7,065 other translates. The regular series computation agrees with the binary-cube calculation on all 729,397 monomial comparisons. The proof for arbitrary dimension is in the paper.
* The extracted [source package](../arxiv.tar.gz) regenerates all four example files byte for byte and the next invocation recognizes every checkpoint. The independent reader verifies the two kernel tests at each piece, the graph hypotheses including 54,116 vertex-deletion cases, the double covers and all 141 simple balanced cycles. Each edge is used once. A repeated vertex inserted in the first cycle of each file was rejected. No computational exclusion depends on these examples.
* The [formal checks](../lean/README.md) cover parts of the affine and graph arguments. All seven modules compiled in Lean 4.36.0 with warnings as errors and passed replay by `leanchecker`. The separate Nanoda check accepted all 49 named declarations and dependencies with just the standard `propext`, `Classical.choice` and `Quot.sound` permitted. The complete general proof remains in the paper.

## Source and typesetting

[The builder](../bundle.py) wrote 29 archive members including the manifest and compared every extracted file with its input. It ran pdfLaTeX three times on that extraction. The log contained no warnings or overfull or underfull boxes. All 13 pages were rendered and inspected individually. The example, algebra and Lean checks used the extracted ancillary files.

| File | SHA-256 |
|---|---|
| [PDF](../paper.pdf) | `061a3c5ac712111901e6098cc84c38a6afed6a2c2c9bbdd07dfa1867be4ec574` |
| [Source archive](../arxiv.tar.gz) | `a1a5f5f783ef86ea53c3c9c0b68e80f9bda84e3c1da79dcb7494a0da94eb7cb7` |

## Prior work and contributions

Klas Markström asked the graph question in [Even cycle decompositions of 4-regular graphs and line graphs](https://doi.org/10.1016/j.disc.2011.12.007). A. Diko and J. Mazák give it as [Section 7, Question 4](https://arxiv.org/html/2611.41240v1#S7). The algebraic setting comes from [Bouchet’s isotropic systems](https://doi.org/10.1016/S0195-6698(87)80027-6). The assembly uses [Theorem 1.1 of the cycle double cover proof](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_proof.pdf) and [Oum’s exposition](https://arxiv.org/abs/2607.16356v3). The [earlier network argument](../../networks.tex), [local choices and rank criteria](../../separators/) and [two-tree construction](../../distant/) provide the starting points. The new interpolation and active subgraph proofs are given in full.

Nazeeh Abdul-Hadi selected the question and directed the investigation. OpenAI Codex developed the mathematical arguments, programs, formal proofs and manuscript. Separate Codex reviewers checked the proof, identified the zero-coefficient example and suggested the degree clarification. There has been no external peer review or arXiv submission.
