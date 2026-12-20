# Removing balanced cycles from quartic graphs

**Partial progress on [Markström’s question](https://arxiv.org/html/2611.41240v1#S7).** A cycle with a highly connected remainder always exists in the class in the question. Even a shortest such cycle can fail to extend to a partition. We give both outcomes on the same graphs, with no upper bound on the order. The unrestricted question is open.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source bundle](arxiv.tar.gz) · [Verification and credit](checks/record.md) · [Lean 4 coverage](lean/README.md) · [141-vertex instance and partition](checks/prime13.json) · [Replay](checks/README.md)

## Main results

A cycle is simple. Its vertices can belong to other cycles in a partition. For weights in the two-element field, a cycle is balanced if its sum is zero. Suppression replaces paths whose internal vertices have degree two by individual edges.

* **Theorem 1.1** applies to every simple triangle-free 4-edge-connected quartic graph except the complete bipartite graph with parts of size four, which decomposes directly. Delete the edges of a suitable even cycle. The remainder is a subdivision of a loopless 4-edge-connected quartic graph with no four-clique. All subdivision paths have lengths one to three, at most two of length three. Under 3-vertex-connectivity at most one parallel class has both parities. If every four-edge cut isolates a vertex, no class needs both parities.
* **Theorem 2.1** concerns arbitrary even-degree loopless graphs and binary weights. A balanced cycle deletion can preserve the maximum number of edge-disjoint paths between two specified connected vertices if and only if some balanced cycle avoids the union of all minimum cuts between them. The cycle supplied by this criterion need not be the one first found outside those cuts.
* **Corollaries 3.3 and 4.2** give weighted cycle removal. In a simple 4-edge-connected quartic graph without a four-clique one may prescribe a vertex to avoid. In a triangle-free quartic atom one may prescribe two. An atom is a simple quartic graph with at least six edges across every cut with at least two vertices on each side.
* **Theorem 9.1** gives a triangle-free atom of order 10p+11 for every prime p at least 13. Two of its shortest even cycles have length six. One occurs in the displayed partition. The other belongs to no even-cycle partition, though its suppressed graph is simple, triangle-free and 4-edge-connected. The construction uses the two complementary pentagons of the complete graph on five vertices.

## What remains open

A counterexample to the question would give a smaller obstruction with the weights induced by subdivision lengths. A partition of that weighted remainder lifts. The converse implication fails even in the family of Theorem 9.1. Showing that one specified deletion fails excludes only the partitions containing its cycle. A general proof would have to guarantee a successful choice or find another construction of a partition. A counterexample would have to rule out all choices.

The [earlier bound](../separators/) rules out orders through 30. The [unicyclic criterion](../unicycle/) gives another sufficient condition of arbitrary order.

## Reproduction

With Python 3.12 or later and pdfLaTeX, run `python3 bundle.py` in this directory. It creates a fresh output directory, extracts the archive, checks the bytes of every member and compiles the extracted TeX three times with shell escape disabled. The proofs do not use any census as a premise. [Checks](checks/README.md) and [Lean instructions](lean/README.md) describe the separate tests.
