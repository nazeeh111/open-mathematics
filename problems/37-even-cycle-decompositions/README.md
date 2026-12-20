# Even-cycle decompositions of triangle-free quartic graphs

**Open. Investigation paused after the December 2026 consolidation. A counterexample has at least 31 vertices.** The [separating-triples paper](separators/) gives the bound through order 30. Under the vertex hypothesis of the question it also gives a balanced cycle decomposition for every even binary weighting through order 28. The paper includes sufficient conditions with no bound on the number of vertices.

[Order-bound paper](separators/paper.pdf) · [LaTeX and ancillary programs](separators/arxiv.tar.gz) · [Verification record](separators/checks/record.md) · [Lean coverage](separators/lean/) · [Remaining gap](separators/README.md#what-remains-open)

**[Prescribed pairings and four-edge cuts](transitions/)**. A counterexample exists if and only if one exists under the weaker condition that a single vertex meets every triangle, with simplicity, 3-vertex-connectivity and degree four retained. The proof constructs a triangle-free graph from two copies of a vertex deletion. Under a packing bound, a smallest counterexample would also have at least half its vertices rounded down on the even side of every nontrivial four-edge cut. The paper gives sufficient conditions for joining two odd-order graphs and for trees of pieces. The [376-vertex example](transitions/checks/cycles.json) has 135 simple even cycles covering all 752 edges once. Lean verifies parts of the proof. [Paper](transitions/paper.pdf) · [LaTeX and ancillary files](transitions/arxiv.tar.gz) · [Verification and credit](transitions/checks/record.md) · [Lean coverage](transitions/lean/) · [Remaining cases](transitions/README.md#remaining-cases)

**A further result without an order bound.** If one side of a vertex partition induces a 2-connected bipartite graph and the other a connected graph with just one cycle, two bipartite subgraphs of even degrees suffice. This handles the case left by the earlier parity test when attachments occur in pairs. [Paper](unicycle/paper.pdf) · [Source](unicycle/arxiv.tar.gz) · [Proof and verification](unicycle/)

**Removing a cycle.** The [removal theorem](removal/) gives a smaller 4-edge-connected graph with a binary weighting. A balanced partition there would lift to the original graph. A family of triangle-free quartic atoms shows why the choice of cycle matters. On the same graph one shortest even cycle occurs in a partition and another occurs in none. [Paper](removal/paper.pdf) · [LaTeX and ancillary programs](removal/arxiv.tar.gz) · [141-vertex example](removal/checks/prime13.json) · [Independent checks](removal/checks/record.md) · [Lean coverage](removal/lean/)

**Girth at least 16.** Every simple quartic graph of girth at least 16 with all cuts separating two cycles of size at least eight has a partition into simple even cycles. Under that cut bound, only odd orders and girths 5 through 15 remain possible for a counterexample. The theorem also allows smaller cuts subject to a bound on disjoint shores. A graph on 297,651 vertices with a separating triple admits 11,025 simple even cycles covering every edge exactly once. [Paper](neighbourhoods/paper.pdf) · [Source bundle](neighbourhoods/arxiv.tar.gz) · [Example and checks](neighbourhoods/checks/) · [Verification and credit](neighbourhoods/checks/record.md) · [Lean coverage](neighbourhoods/lean/)

**Cuts separating two cycles.** In a finite simple triangle-free quartic graph let `l` denote the length of a shortest even cycle. If every cut separating two cycles has size at least `l + 4`, the edges split into two bipartite even-degree subgraphs and hence into simple even cycles. [Paper](boundary/paper.pdf) · [Source bundle](boundary/arxiv.tar.gz) · [Example](boundary/checks/graph33.json) · [Verification and credit](boundary/checks/record.md) · [Lean coverage](boundary/lean/)

**Through 90 under cut and parity hypotheses.** A simple triangle-free 3-vertex-connected quartic graph with no nontrivial four-edge cut and at most 90 vertices decomposes into simple even cycles if its order is even or some separating triple leaves an odd component. In that range the graphs requiring more than two bipartite even-degree layers are exactly the Petersen arrangements. The first even example has 86 vertices and a partition into 16 simple even cycles. [Paper](flows/paper.pdf) · [Source bundle](flows/arxiv.tar.gz) · [Example](flows/checks/witness/petersen-86.json) · [Verification and credit](flows/checks/record.md) · [Lean coverage](flows/lean/)

**Two bipartite layers.** For a counterexample of even order, pack disjoint sets with at least four vertices inside and four outside. Count a side of a four-edge cut twice. Count a connected set once if exactly three outside neighbours each receive two edges from it and there are no other leaving edges. Some packing must score at least six. In particular, a 4-vertex-connected counterexample of even order would need three disjoint sides of nontrivial four-edge cuts. The 100-vertex Petersen example has no split into two layers, yet it admits 26 simple even cycles partitioning its edges. [Paper](splits/paper.pdf) · [LaTeX and ancillary files](splits/arxiv.tar.gz) · [Example](splits/checks/witness/petersen.json) · [Verification and credit](splits/checks/record.md) · [Lean coverage](splits/lean/)

**Interpolation and three terminals.** Subdivide three marked edges in each of a collection of odd-order quartic pieces. Identify the resulting terminals in pairs according to a simple 3-edge-connected cubic graph. Two binary rank tests on each piece ensure a partition into balanced simple cycles for every binary weighting of even total. The examples have nonbipartite interiors of unbounded order. This gives a sufficient condition for Markström’s question. [Paper](routing/paper.pdf) · [LaTeX and ancillary files](routing/arxiv.tar.gz) · [Examples and verification](routing/checks/) · [Verification record](routing/checks/record.md) · [Lean coverage](routing/lean/)

**Small separators and balanced cycles.** Count the edges leaving a vertex set in pairs at each outside vertex, rounding up. For a counterexample of even order or girth at least 48, at least three disjoint sets must each have at most five outside neighbours and at most ten leaving edges, with four or more vertices on each side. The new paper also treats a family with arbitrarily many such sets. Its [two-tree construction](distant/contact.tex) has independently checked partitions on 60, 98, 152 and 304 vertices. [Statement and gap](distant/) · [Paper](distant/paper.pdf) · [Source](distant/arxiv.tar.gz) · [Verification record](distant/checks/record.md) · [Lean coverage](distant/lean/)

## Earlier theorem through order 26

The computer-assisted theorem below proves that every finite simple triangle-free 4-edge-connected 4-regular graph of order at most 26 has an edge partition into simple even cycles. The cycles may share vertices. Their number and lengths are unrestricted.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [arXiv source archive with ancillary programs](arxiv.tar.gz) · [Verification record and credit](checks/record.md) · [Replay instructions](checks/verification.md) · [Lean coverage](lean/README.md) · [Research plan](../../RESEARCH_PLAN.md#m37)

[Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007) asks for a 3-vertex-connected example. Every cut of a quartic graph is even. In a simple quartic graph, each shore of a two-edge cut has at least three vertices. Deleting the endpoints on one side would disconnect the graph after at most two deletions. Thus the theorem covers the stated connectivity assumption. [Diko and Mazák, section 7, Question 4](https://arxiv.org/html/2611.41240v1#S7) rule out examples through order 20. The present proof is independent of that census.

## How the bound is obtained

A split contracts the two shores of a nontrivial four-edge cut in turn. An atom has no such cut. The proof first establishes tests on individual atoms which guarantee that a decomposition can be lifted through arbitrary sequences of splits. A binary cycle-space argument can cover many signings simultaneously. For the rest, a transition word specifies the two pairs of incidences at each vertex. Following the pairs recovers every cycle. Each orbit must be simple, and the orbits must use every edge exactly once.

| Graph after reductions | Method |
| --- | --- |
| Atoms through 15 | [Signed tests](paper.tex) covering every root, pairing, switching class and required smoothing. |
| One central atom of order 16 or 17 | [A forest test](sixteen.tex), [three-dimensional kernels](seventeen.tex) and direct certificates for residual cases. |
| Graphs with a split through 26 | The size of the smaller shore bounds the central atom by 20. [Separate estimates and five finite patterns](apex.tex) handle the larger centres. |
| Even-order atoms through 26 | [A rank bound](shortcuts.tex) forces a small separated part when there is no full independent family. [Six-port routings](six.tex) and [signed triangle replacement](even.tex) complete the reduction. |
| Atoms of orders 19, 21 and 23 | Use a [six-edge cut](six.tex), an [induced hexagon](hexagon.tex), or the [remaining labelled completions](without.tex). |
| Atoms of order 25 | Separate [six-edge cuts](arms.tex), [squares](square.tex) and [girth at least five](five.tex). |

The completeness checks use labelled counts, canonical forms or independent constructions of the required inputs. The computational proof provides positive witnesses for every required case. It does not extrapolate from a random search. The order-17 step alone uses 86,223,660 distinct isomorphism classes, corresponding to 28,797,220,460,586,826,422,720 labelled graphs.

## Beyond the order bound

The [large-girth results](girth.tex) and [extension](large.tex) establish sufficient conditions at arbitrary orders. For example, at girth at least six with every cut separating at least five vertices on each side of size at least twelve, the ordinary conclusion holds at even order or in the presence of a hexagon or octagon. At girth at least 129 the same cut condition suffices at both parities. [Small separators](boundary.tex) constrain even-order obstructions even when there are squares. There are also [conditions on vertices or edges meeting unbalanced cycles](transversals.tex).

The proof leaves open whether an atom beyond the tested ranges can prevent a decomposition, either on its own or as part of a triangle-free expansion. Every splitting of a counterexample must contain an atom of order at least 16. Failure of the sufficient rank criterion alone cannot settle the problem. The [85-vertex example](networks.tex) has no partition into two bipartite even-degree subgraphs, yet [its explicit partition](checks/data/example.json) uses 13 simple even cycles.

## Reproduction

Run the following from this directory. The small mode checks the integration on a subset. The [full replay](checks/verification.md) requires a C++17 compiler, Python 3.10 or later and the pinned order-17 graph streams or generator. It can take substantial CPU time.

```sh
(cd checks && sha256sum -c SHA256SUMS)
sh checks/verify.sh --small
python3 checks/example.py
sh lean/verify.sh
```

[The builder](bundle.py) uses Python 3.12 or later and pdfLaTeX. Run `python3 bundle.py` to create a fresh directory under `.build/`. It writes a source archive, compares every extracted member and compiles the extracted paper three times with shell escape disabled. The large compressed certificate streams are in [the pinned data directory](https://github.com/nazeeh111/open-mathematics/tree/2974744878f990372edf48810c61c7431a2614f0/problems/37-even-cycle-decompositions/checks/data), with [SHA-256 digests](checks/SHA256SUMS). They are unnecessary for typesetting.

The Lean proofs cover the four-port and six-port calculations and both directions of the two-layer criterion, including the passage from a binary certificate to simple cycles. The structural reductions and numerical census remain outside the formal proofs. This is a research preprint without external peer review.
