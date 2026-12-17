# Even cycles across a unicyclic vertex set in a quartic graph

**Theorem.** Partition the vertices of a finite simple 4-regular graph into two sets. Suppose one set induces a 2-vertex-connected bipartite graph and the other induces a connected graph with exactly one cycle. Then the edges partition into two bipartite graphs of even degrees. Each of these can be decomposed into simple even cycles.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source and ancillary files](arxiv.tar.gz) · [Verification and credit](checks/record.md) · [Examples](checks/README.md) · [Lean 4](lean/README.md)

There is no upper bound on the order or restriction on triangles. The application to [Markström’s question](https://arxiv.org/html/2611.41240v1#S7) is a necessary condition on any counterexample. It cannot have such a vertex partition. This is an additional result beyond [the bound of 30](../separators/). The existence question remains open.

## What changes at an odd cycle

Write the connected unicyclic side as a cycle with one tree at each position, allowing a single vertex as a tree. Each tree sends an even number of edges to the bipartite side. The earlier bond argument can fail when every vertex sending two edges to the trees sends both to the same tree. The present paper counts vertices of degree two in a marked subgraph of a tree. The resulting binary linear form detects choices that the edge count misses. A second form and a lemma about bonds give a cut on which the two layers can close around the cycle.

The two [examples](checks/examples.json) have orders 51 and 60. They are simple, triangle-free, 3-vertex-connected and quartic. Both meet the obstruction to the earlier bond test for the indicated partition. The edge labels in the examples directly certify their decompositions.

## Checking the result

From this directory, use the following commands.

```sh
python3 -B checks/examples.py
python3 -B checks/audit.py
python3 -B checks/paired.py
python3 -B checks/lift.py
sh lean/verify.sh
python3 -B bundle.py
```

The [builder](bundle.py) needs Python 3.12 or newer and pdfLaTeX. It makes a fresh archive under `.build/`, checks each extracted file and compiles the extracted text three times without shell escape. The auxiliary checks need only the standard Python library. For the formal part use Lean 4.36.0 with its bundled libraries. The archive includes the two shared modules from [the earlier study](../separators/lean/). Run the same proof checks from `anc/unicycle/` after extraction.

## Boundary of the result

The theorem uses a bipartite remainder that stays connected on deletion of any vertex. The proof does not handle all connected remainders with cut vertices, or a general collection of interacting cycles on the other side. The [earlier 85-vertex example](../networks.tex) cannot split into two bipartite even-degree subgraphs and still admits an even-cycle decomposition. Therefore a proof for the entire class will need to allow decompositions beyond two such layers.

[Problem and other results](../README.md) · [Research plan](../../../RESEARCH_PLAN.md#m37)
