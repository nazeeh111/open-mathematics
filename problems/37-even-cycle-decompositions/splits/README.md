# Splitting quartic graphs into two bipartite graphs of even degrees

**Partial result for [Markström’s question](https://arxiv.org/html/2611.41240v1#S7).** Every finite simple triangle-free 4-vertex-connected quartic graph of even order with no nontrivial four-edge cut has a partition into simple even cycles. The proof gives two bipartite subgraphs of even degrees, allowing degree four within a subgraph.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source and ancillary files](arxiv.tar.gz) · [Examples](checks/) · [Lean 4 coverage](lean/) · [Verification and credit](checks/record.md)

## A condition for 3-vertex-connectivity

Suppose the graph is simple, triangle-free, quartic, 3-vertex-connected and of even order. Pack pairwise disjoint vertex sets, each with at least four vertices inside and at least four outside. Use the following weights.

| Boundary of a set | Weight |
|---|---:|
| Four edges | 2 |
| Six edges with exactly three outside neighbours receiving two edges each, and connected interior | 1 |

If the maximum total is at most five, the two subgraphs exist. When all cuts separating at least two vertices on each side have at least six edges, a counterexample of even order would therefore require six disjoint sets of the second kind. When the graph is 4-vertex-connected, a counterexample of even order would require three disjoint sides of nontrivial four-edge cuts.

The [linear criterion](allocation.tex) starts with a minimum-dimensional optimum in the linear matroid matching theorem. It reduces a sufficient condition to finding two functionals on a quotient. The [exchange lemma](exchange.tex) lets the local choices attain both consistency and spanning. The [graph proof](graphic.tex) counts boundary ranks only for a minimal family violating the dimension bound. This keeps the count independent of the number of regions with four or five outside neighbours. The [cube examples](examples.tex) have arbitrarily many such regions.

## Scope and gap

The same packing bound applies in odd order if the minimum-dimensional optimum uses a proper subspace of the binary Lagrangian. That need not be assumed at even order. The whole-space case at odd order and larger packings still require other arguments. Failure of the two-layer criterion does not certify absence of an even-cycle decomposition. The [100-vertex example](checks/witness/petersen.json) has ten disjoint six-edge regions, a partition into 26 simple even cycles and no two-layer partition. The lower bound on the number of layers follows analytically from the Petersen graph.

This result has no order limit and leaves the [general question](../) open. The separate [through-order-30 proof](../separators/) still applies with its original hypotheses.

## Reproduction

Run `python3 -B bundle.py` with Python 3.12 or newer and pdfLaTeX. The builder produces a new archive, extracts and compares its contents, typesets the extracted source three times and rejects typesetting warnings. The [reader](checks/replay.py) reconstructs the two graphs and checks the table in the manuscript, graph properties and all cycles. See [check instructions](checks/README.md) and [formal coverage](lean/README.md) for the independent checks. No computational exclusion of graphs is used in the new proof.
