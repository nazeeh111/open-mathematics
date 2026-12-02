# Every boundary side is usable in a bridgeless rank-four chamber

**Theorem.** Suppose a simplicial convex 3-polytope has a vertex tetrahedralization with four interior edges and a bridgeless cell dual. Every edge of its boundary dual belongs to some Hamiltonian cycle. In particular each boundary facet admits at least two distinct pairs of contacts. The cycles for different edges may differ.

Fix a boundary-dual edge $e$. We shorten the degree-two runs of the cell dual so that a cycle using a designated edge of the shortened sphere gives a cycle using $e$ of the original sphere. A single column consists of two triangles, with one common rung and four outside port edges. A run is the corresponding two-row ladder. The [strip decomposition](../factors/strip-kernel.md) identifies all such patches and the unchanged adjacencies at their ends.

## A four-column reduction for one used edge

If $e$ is exterior to the interiors of all ladders, keep the same contact across the applicable patch boundary or between singleton facets. Shorten every run by the [chord-shortening rule](../factors/chord-shortening.md). Substitution preserves which exterior contact edges are used. Otherwise $e$ is in exactly one ladder, either a rung or a row edge joining consecutive columns. Retain that ladder until all others have been shortened by the chord rule.

On the marked ladder a *signature* lists the possible pairings of exterior ports of spanning path systems, with no internal closed component. Its marked signature additionally requires use of a specified edge. Inspect one column containing the edge. For a rung mark, the permitted local states have the rung used; for a horizontal seam use the right port of the column to its left, in the appropriate row. In the [port table](../factors/tree-ports.py) these states are obtained by removing the corresponding forbidden-contact set `TAGS[mark]` from the elementary set `EMPTY`. The whole marked signature is the series join of the unmarked prefix, this elementary restricted column, and the unmarked suffix. Empty factors act as identities.

The four possible prefix and suffix length classes are zero, one, positive even, and odd at least three. Their representatives have lengths 0, 1, 2, 3 respectively, by the [strip parity recurrence](../factors/strip-kernel.md). The checker considers all pairs of classes. For each marked ladder of length at least two it finds a representative of length between two and four, no longer than the original, with a designated rung or port whose marked signature is contained in the original marked signature. If the indicated port faces outside the replacement disk, mark that exterior adjacency in the full sphere. The one-column case is unchanged. These are tests of finite sets of nine states; the length classification extends them to all runs. Given a cycle of the shortened sphere using the designated edge, replace its restriction to this ladder by the corresponding path system using $e$. Then undo the other shortenings in reverse order.

The designated edge may differ from the original edge in type and position. Only the inclusion of the allowed port pairings is needed for cycle substitution.

The shorter marked disk with at least two columns has private intermediate rim vertices and the same four side edges. Its interior edges have private endpoints. It also shortens the abstract tetrahedral ball about the same interior axis. No tetrahedron outside the patch involves a private rim vertex, and the only contacts with the complement are the two unchanged end triangles and their subfaces. In the cell dual this replaces a path by a shorter path with the same terminals, preserving bridgelessness.

## Keeping track of the underlying ball

In unmarked two-column and unchanged replacements the same argument preserves the abstract ball. When a long run on axis $pq$ with rim ends $a,b$ is shortened to one column, the chord rule ensures $ab$ is absent from the current boundary. If $ab$ is absent from the entire mesh, the one new tetrahedron $pqab$ meets the complement along exactly the two old end triangles and their subfaces. Every additional face of the new tetrahedron contains $ab$. The topological substitution replaces the join of $pq$ with a rim path by its unsubdivided tetrahedron. It preserves the rank and bridgelessness of the cell dual. A coincident exterior tetrahedron or an exterior tetrahedron across both ends would already contain $ab$.

If $ab$ was an interior mesh edge, the simplicial map of the [chord-shortening proof](../factors/chord-shortening.md#size-and-interior-edge-certificates) now sends it to a boundary edge. The reduced sphere therefore bounds a binary tetrahedron chain after at most three extra edges are added. Every subsequent shortening, including the marked shortening along its rim path, continues to map this chain to a filling and cannot increase its added-edge budget. Thus the final marked sphere has either a bridgeless abstract ball of rank four on its boundary vertices or a binary filling using at most three extra edges. All its vertices lie on its boundary in the ball case.

Without the marked ladder the counting bound gives at most $10(4-1)=30$ triangles when each run costs at most two columns. The one marked run may cost two additional columns, hence the final bound is 34 triangles.

In the genuine-ball case, suppose that a boundary vertex $x$ has degree three with neighbors $a,b,c$. Its link is a triangulated disk with boundary $abc$. If it had no internal vertex, $xabc$ would be the only tetrahedron containing $x$, meeting other cells only at $abc$. This would give a leaf in the cell dual. Thus some interior mesh edge $xq$ exists, with a link vertex $q$ adjacent to a boundary vertex of the link, say $a$. Such a pair exists by connectivity of the link. In the simplicial collapse $x\mapsto a$ the edge $xq$ maps to $aq$, already present in the mesh. If $aq$ is an added edge, its own image is the same pair; if it is a boundary edge, it costs nothing. The collapsed sphere therefore has a binary filling with at most three added edges. The boundary triangle chain maps correctly as in the [stacking argument](edge-budget.md). The tetrahedral sphere itself has the required cycles.

## The three-edge and four-edge alternatives

For a sphere with at most 34 facets admitting a three-edge binary filling, attach the [16-facet compulsory-side chamber](aedge16.md) at one endpoint of the desired dual edge, with the compulsory side identified to that edge. The new sphere has at most 48 triangles and a binary filling with at most six extra pairs because the cap triangles cancel in the sum of the chains. The [six-edge catalogue exclusion](five-budget.md) gives a boundary Hamiltonian cycle. Its restriction to the inserted chamber uses exactly two cut edges and closes to a Hamiltonian cycle on that chamber after the cap is restored. The compulsory side must be used; closing the complementary path therefore gives the required marked cycle of the reduced sphere. When a degree-three vertex was collapsed, lift the marked edge through triangle expansion in the cubic dual. External edges have the same usage and an internal triangle edge is used exactly when the opposite external edge is used. [Triangle-expansion argument](aedge16.md)

It remains to examine a triangle-free cubic polyhedral graph of order at most 34 bounding a bridgeless rank-four ball. All cubic polyhedral graphs of these orders are Hamiltonian. [Holton and McKay, 1988](https://doi.org/10.1016/0095-8956(88)90075-5) If some edge lay on no Hamiltonian cycle, the other two at each endpoint would be compulsory. Such a graph belongs to [McKay's exhaustive triangle-free a-edge catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html). For each record the C++ checker starts paths at node zero and explores all allowable unused neighbors. An unused node with fewer than two available neighbors rules out closing a cycle. Once every edge has occurred on some Hamiltonian cycle, the search for a forbidden edge is complete. For the records with forbidden edges, the Python checker exhausts the four-edge covers of the boundary triangles, including extensions of smaller covers, and every binary filling on them by [column elimination](minimum_seed.md). For each candidate it tests whether deletion of some dual adjacency separates its two ends. The sum of the tetrahedra of any four-edge mesh would be among these fillings. A bridge in every filling excludes the required bridgeless ball.

| Boundary order | a-edge records | Records with a forbidden edge | Records with a four-edge filling | Distinct fillings across records |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 1 | 0 | 0 | 0 |
| 18 | 1 | 0 | 0 | 0 |
| 20 | 4 | 0 | 0 | 0 |
| 22 | 13 | 0 | 0 | 0 |
| 24 | 58 | 1 | 1 | 1 |
| 26 | 279 | 7 | 3 | 3 |
| 28 | 1,406 | 26 | 13 | 13 |
| 30 | 7,525 | 146 | 39 | 39 |
| 32 | 40,659 | 776 | 127 | 127 |
| 34 | 225,731 | 4,407 | 381 | 381 |

Across 275,677 input graphs, 5,363 have a forbidden edge and 564 have a four-edge filling. Each of those 564 has exactly one such chain, and each chain has a bridge. Lifting the marked cycle therefore proves the theorem. With the [rank-three contact lemma](../factors/two-three.md), this settles gluing a rank-three and a rank-four chamber across a triangle or a corridor of single tetrahedra. The case of one bridgeless rank-seven chamber remains open here.

## Replay

Run from the catalogue directory with Python 3, a C++20 compiler, curl and bzip2. The Python driver checks the SHA-256 digest and exact record count of each uncompressed catalogue file. The catalogue's completeness is an external input. No geometric realizability test is required to discard a filling containing a bridge.

```sh
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/planarcubic_aedge_{16,18,20,22,24,26,28,30,32}.pc'
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/planarcubic_aedge_34.pc.bz2'
bzip2 -dc planarcubic_aedge_34.pc.bz2 > planarcubic_aedge_34.pc
c++ -O3 -std=c++20 four-contacts.cpp -o /tmp/four-contacts
python3 four-contacts.py . /tmp/four-contacts
```

The complete checker took 2 minutes 7 seconds elapsed (52 seconds of user CPU) on an Apple-silicon Mac.

The local strip recurrence has Lean verification for the unmarked parity states. The marked-state comparison, exhaustive graph and chain checks, and the geometry of the reduction are outside Lean. Nazeeh Abdul-Hadi specified the vertex-only problem and the all-mesh standard. OpenAI Codex developed the marked-edge reduction and performed the catalogue checks.
