# Verification and credit

**Status.** This is a partial result on [Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007), [Diko and Mazák, Question 4](https://arxiv.org/html/2611.41240v1#S7). The general problem remains open. The sufficient condition in Theorem 1.1 uses the actual shortest even cycle length. The graph sought could have smaller cuts.

[Paper](../paper.pdf) · [Source and ancillary files](../arxiv.tar.gz) · [Checking instructions](README.md) · [Lean coverage](../lean/README.md)

## Argument

The new proof uses a partition of the vertices outside an induced bipartite subgraph. Its two local lists correspond to a subspace and its orthogonal complement. The dimension estimates track assignments with the incident edges to the deleted graph fixed to zero and assignments with them free. In an equality case, the conditions at three groups reduce to one linear equation. A second use of the order of cross edges, followed by a parity argument, resolves the extra common neighbours possible at a six-cycle. This yields the bound of four more than the shortest even cycle length on the size of each cut separating two cycles.

The proof uses [Lovász’s linear matroid matching theorem](https://lovasz.web.elte.hu/morepapers/singular.pdf), Theorem 4 including its statement for arbitrary fields. Its even-order input is the [earlier splitting theorem](../../splits/). Theorem 7.1 gives one set of independent sites for the stated family of weightings. The resulting edge partition may depend on the weighting. Theorem 8.1 bounds the effect of changing the weights using the smaller of two incidence counts at each outside vertex. For Theorem 9.1, [the earlier cycle selection and transfer results](../../distant/) supply an even cycle and the estimates on its complement. The one-mark cycle certifies that the resulting functional differs from the unit functional. No finite graph census is used to prove the general results.

## Independent checks

Nine bounded internal reviews separately addressed the two lists, pattern counts, charge bounds, initial square proof, signed theorem, large-girth transfer, extension to longer cycles, equality at a six-cycle, and the final shortest-cycle and rank arguments. The following details were checked or clarified during review.

* The second list spans the orthogonal space even when the first space has deficient rank. The generator identity only uses isotropy and independence on the chosen sites. An independent small-space test covered 550 isotropic spaces on up to three sites and ten selected larger inputs.
* The dimension of the remaining open port space appears with a positive sign in the doubled count. Checks included 1,024 smoothings and 13,687 orders of boundary coordinates.
* A singleton component with one port contributes at least one half. The exact value also counts the visits on its port edge. Equality in Section 6 concerns the actual charges before applying the packing bound.
* The three-condition elimination was checked both from the coefficients and on the possible Boolean tables. The revised centre order was checked on 5,535 small graph and matching combinations with 15,980 legal centre runs.

Two checks of the [order-33 graph](graph33.json) start from different data. The [edge-list reader](replay.py) verified 6,018 vertex-deletion tests and 15,518 flows, and checked both layers and all ten simple even cycles. The [second reader](tree.py) rebuilt the graph from the cycles printed in the source. It exhausted 1,149,017 subsets of spanning-tree edges. Among nonempty cuts below eight it found only the 33 isolating vertices and the 66 isolating adjacent pairs. All six negative controls were rejected. The positive example was reproduced byte for byte.

The [signed tests](signed.py) covered all 182,528 even switching classes on six graphs. For the [35-vertex rank test](rank35.py), the first check used connected subsets and binary elimination. The [second check](cut35.py) used 175 six-cycles, 7,455 flows and direct propagation of incidence equalities. Both gave cyclic cut minimum twelve and full residual rank. See [the verification instructions](README.md) for the coverage proofs.

The Lean 4.36.0 files prove parts of the argument including the local expansion, implications of spanning and consistency, lifting to a simple cycle partition, rank and cost bounds, and the eliminations and inequalities at equality. The structural graph arguments, the existence of the required linear data and the cited results are outside this formal coverage. The 15 modules compiled with warnings as errors. Lean’s `leanchecker` replayed them. Nanoda independently checked the 81 audited theorems with dependencies, allowing only the standard principles `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms.

The 40-member archive includes SHA-256 hashes for all other members. The PDF was compiled from the extracted sources in three passes with no warnings. All 29 rendered pages were inspected. Programs and formal sources from earlier build directories were compared with the final extracted files so the completed checks could be reused.

| File | SHA-256 |
|---|---|
| `paper.pdf` | `d79057ade4e6a18f67b8c28a87d41ea1ef01a8d7149d8de4aafc2e8194b85a5a` |
| `arxiv.tar.gz` | `79bdbf9965856a235acf616b494c119237cf6e3271a69444ea08fbdb219cc5d2` |

## Contributions

Nazeeh Abdul-Hadi chose the question and directed the investigation. OpenAI Codex developed the mathematical arguments, examples, programs, Lean proofs and manuscript. Separate Codex reviewers reconstructed the proofs, tested the signed inputs and provided the 35-vertex example. These are internal checks. No external peer review or arXiv submission has taken place.
