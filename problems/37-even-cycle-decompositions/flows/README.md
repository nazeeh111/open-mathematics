# Four-flows, Petersen contractions and even-cycle decompositions of quartic graphs

**Partial answer to [Markström’s question](https://arxiv.org/html/2611.41240v1#S7).** Let a graph be finite, simple, triangle-free, 3-vertex-connected and 4-regular. Suppose every cut leaving at least two vertices on each side contains at least six edges. Through order **90** there is a partition into simple even cycles in either of the following cases.

* The order is even.
* Deleting some three vertices disconnects the graph and leaves a component of odd order.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source bundle](arxiv.tar.gz) · [Witnesses](checks/witness/) · [Independent reader](checks/) · [Lean coverage](lean/) · [Verification and credit](checks/record.md)

## Why 90

The proof uses the [two-layer criterion](../splits/). If the criterion fails under the stated assumptions, a minimal family of linear conditions gives an auxiliary graph with no nowhere-zero four-flow. Through order 90 the auxiliary graph must be the Petersen graph. The original graph then consists of ten connected private graphs joined by fifteen contacts according to Petersen adjacency. At each end of a link the contact has two neighbours in that private graph.

Each private graph has at least seven vertices and thus at most twelve. Splitting off the three contacts of each private graph gives pieces of order at most fifteen, including the central line graph of the Petersen graph. The [separating-triples theorem](../separators/) gives the required cycle partition. This is where the order-15 computer-assisted result enters.

In this range two bipartite subgraphs of even degrees suffice exactly outside the Petersen arrangements. The [85-vertex](checks/witness/petersen-85.json) and [86-vertex](checks/witness/petersen-86.json) examples have no such pair of subgraphs. The witnesses give sixteen simple even cycles in each case.

## Four-flows with few odd vertices

[Theorem 2.1](fourflows.tex) extends [Lai’s small-order theorem](https://doi.org/10.1002/jgt.3190190311). A connected bridgeless multigraph with at most sixteen vertices of odd degree admits a nowhere-zero four-flow exactly when it has no contraction onto the Petersen graph. The number of even vertices is unrestricted. [Theorem 3.1](forced.tex) bounds the dimension of the linear equations on the incidences at one vertex that hold in all such flows. The bounds at six and fourteen odd vertices are sharp.

## Scope and reproduction

The [general question](../) remains open. The unrestricted order bound here is still 30. The result through 90 requires the cut hypothesis and an order or separator condition. A more general version in Theorem 7.1 covers the case where the minimum-dimensional optimum in equation (2) is a proper subspace.

Run `python3 -B bundle.py` with Python 3.12 or later and pdfLaTeX. It builds a source archive, verifies the extracted files and compiles the paper from them three times. The extracted directory contains `anc/SHA256SUMS`. From its top level use `shasum -a 256 -c anc/SHA256SUMS`. See the [direct check](checks/README.md) and [formal replay](lean/README.md).
