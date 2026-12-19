# Interpolation on binary Lagrangian spaces and balanced cycle decompositions

**Markström’s question is open.** This paper gives a sufficient condition at all orders. It applies to assemblies of quartic graphs whose pieces need not have bipartite interiors. It also gives a path theorem for any number of terminals.

[Paper](paper.pdf) · [LaTeX and ancillary files](arxiv.tar.gz) · [Verification and credit](checks/record.md) · [Lean coverage](lean/README.md) · [Previous results](../README.md)

## The graph theorem

Start with a finite simple 3-edge-connected cubic graph. At each vertex choose a connected loopless quartic graph of odd order $n$ and mark three different edges. Subdivide these edges once and assign the three new vertices in any order to the three links at this vertex of the cubic graph. Identify the two assigned vertices on each link.

[Theorem 5.1](assembly.tex) proves that **every binary edge weighting of even total admits a partition into balanced simple cycles** if the following two tests succeed at every piece. A cycle is balanced if the sum of its edge weights is zero modulo two. Taking every weight to be one gives a partition into simple even cycles.

1. On the graph before subdivision choose $(n-1)/2$ vertices. Solve over the two-element field for bits on the edges. Require even degrees in the selected edge set and require all four bits to agree at each chosen vertex. The solution space should have dimension two, with a nonconstant vector taking a different bit on one of the three marks than on the other two.
2. Choose another set passing this test with a different mark singled out.

A tree and connected unicyclic complement of the appropriate sizes supply a test whenever the unique cycle distinguishes a mark. In [Corollary 6.1](family.tex) the pieces can independently have any order $4m+1$ for $m\ge3$ before subdivision. The resulting graph is simple, triangle-free, 3-vertex-connected and 4-regular. With the Petersen graph as the cubic graph it cannot split into two bipartite even-degree graphs. The [145-vertex example](checks/witness/unit.json) has a verified partition into 33 simple even cycles.

## Why the tests work

The [interpolation theorem](affine.tex) selects a point on an affine translate of a binary Lagrangian space at which specified independent affine functions are nonzero. At every coordinate pair one entry is zero or the entries agree. The proof handles translates where a denominator vanishes by combining terms with the same evaluation point.

For a quartic graph this gives [paths joining the terminals in a single cyclic order](paths.tex) while preserving the specified pairings at independent sites. The [two kernel tests](pieces.tex) also give choices of path weights when only two terminals are active. The [assembly proof](assembly.tex) contracts the links that need protection and selects a bridgeless subgraph. Every cycle of this subgraph meets a vertex where the two path weights can be changed. This lets us correct all parities in a cycle double cover. A choice of which path avoids an inactive terminal prevents a repeated vertex after joining paths.

## Scope and replay

The hypothesis requires this particular assembly and two local tests. The argument does not reduce all graphs in [Diko and Mazák’s Question 4](https://arxiv.org/html/2611.41240v1#S7) to these hypotheses. Examples and finite calculations are separate from the general proofs. No graph order is excluded by example testing. The [earlier lower bound](../separators/) remains 31 vertices, and the [small-separator theorem](../distant/) gives other restrictions.

Use Python 3.12 or newer and pdfLaTeX to run `python3 -B bundle.py`. The builder packs the source, compares every extracted member to its input and runs pdfLaTeX on that extraction three times. See the [replay instructions](checks/README.md) and [formal verification notes](lean/README.md). The paper is a research manuscript with partial formal verification. It has not been externally peer reviewed or submitted to arXiv.
