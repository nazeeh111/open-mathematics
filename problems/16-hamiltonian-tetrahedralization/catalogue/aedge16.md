# Three interior edges can force a boundary contact

A simplicial convex 3-polytope can have a vertex-only tetrahedralization
with three interior edges and a bridgeless cell dual, while some boundary
triangle has a side traversed by every Hamiltonian cycle of the boundary
dual. This limits the use of arbitrary prescribed contacts in inductive
gluing arguments.

Take the unique 16-vertex graph in [McKay's triangle-free cubic
polyhedral a-edge catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html).
A cubic polyhedral graph is the graph of a simple convex 3-polytope by
Steinitz's theorem. Its polar is the desired simplicial type. With
0-based record labels, the six undirected Hamiltonian cycles in the
boundary dual have precisely three edges in common, namely
$(3,8),(7,12),(13,15)$. To see the marked restriction at facet 3, its
neighbors are 0, 7 and 8. Its allowable pairs are $(0,8)$ and $(7,8)$.
At the six endpoints of the three compulsory edges there are two
allowable pairs per facet. Each of the other ten facets allows all
three pairs. Consequently two copies of this example always have at
least one compatible pair across a single triangular gluing interface,
for every bijection of the three sides.

Number primal vertices by the deterministic face walk in the checker.
Vertex 5 has six neighbors among the other nine vertices. In every
convex realization, coning all facets missing vertex 5 from that vertex
produces a tetrahedralization. Its only interior edges are the three
spokes to vertices 1, 3 and 7. The cone dual consists of the ten nodes
remaining after deletion of the boundary-dual face corresponding to the
apex. Its twelve edges are covered by the three cycles
$(1,4,9,10,5)$, $(0,1,5,6,2)$ and $(5,6,11,14,10)$. In particular
this is a connected bridgeless chamber of cycle rank three.

For completeness, expanding a cubic node into a triangle preserves the
compulsory-edge property in a precise sense. Hamiltonian cycles
correspond bijectively under expansion, since they use two of the
three incident external edges and the unique path through all three
triangle vertices connecting those ports. Old edges retain their
membership in corresponding cycles. Inside the triangle the edge
between ports $a,b$ is used if and only if the opposite external
edge at port $c$ is used. Hence a compulsory triangle edge contracts
to an incident compulsory edge by this correspondence. The tetrahedron
has no compulsory edge.

Run the following commands from the catalogue directory. The checker
validates a SHA-256 digest and enumerates paths from vertex zero,
closing each spanning path only at an incident edge and keeping one
orientation per undirected cycle. It prints every facet's allowed pairs
and verifies the cover of the cone-dual edges by the three cycles.

```sh
curl -fsSLO https://users.cecs.anu.edu.au/~bdm/data/planarcubic_aedge_16.pc
python3 aedge16.py planarcubic_aedge_16.pc
```

The single verified record suffices for this obstruction. The missing
contact constrains Hamiltonian cycles on the boundary. The conjecture
about Hamiltonian paths in tetrahedralizations remains open.

## A boundary obstruction with nine interior mesh edges

Start with a central tetrahedron, reserving one facet $F$. Glue a
fresh copy of the ten-vertex polytope at each of the other three
facets. In each copy, use the cap corresponding to boundary-dual
vertex 3 and identify the cap side facing node 8 with the host side
shared with $F$. The identifications of the two remaining sides can
be arbitrary. This produces a simplicial sphere, since each step
replaces one closed triangular facet by a triangulated disk with the
same boundary and fresh interior vertices. Its maximal planar graph
has a convex realization by Steinitz's theorem. It has
$4+3(10-3)=25$ vertices and $4+3(16-2)=46$ triangular facets.

In every convex realization each interface is a triangular full plane
section. Indeed, its three sides are true boundary edges. The interface
plane cannot support the hull, since then its three vertices would
span a triangular facet of the simplicial hull. A supporting plane
along each edge can be chosen distinct from the interface plane. The
intersection halfplanes on the section plane contain the interface
triangle and jointly cut out exactly that triangle. Cutting the three
interfaces in succession therefore recovers the four convex chambers
with their stated boundary types. This reasoning still applies when
interfaces meet along a side, since their relative interiors are
disjoint: each dividing cycle on the boundary separates its own
inserted disk from the other disks. Keeping the central tetrahedron
and the three cone meshes constructed above gives a face-to-face
tetrahedralization. Every side of a glue triangle remains a hull edge.
Thus this mesh has precisely nine interior edges, three per copy.

In the cubic boundary dual, each inserted piece has a three-edge cut
connecting it to its complement. Any Hamiltonian cycle uses a positive
even number of edges in each cut, hence exactly two. Inside each
inserted piece its restriction is a spanning path, because a cycle
component there could not belong to the global spanning cycle. Closing
that path with the deleted cap node gives a Hamiltonian cycle of the
corresponding 16-node graph. Compulsory edge $(3,8)$ forces the cut
edge going to $F$ in each of the three copies. The putative global
cycle would use three edges incident to $F$, an impossibility.
Equivalently contracting the three spanning paths would give the
same impossible prescribed edges in a Hamiltonian cycle of $K_4$.
The checker builds a labeled 46-node graph for one choice of
identifications and tests for spanning cycles independently by
enumerating perfect matchings and testing whether their complements are connected.

This construction obstructs a Hamiltonian cycle of the boundary
dual. Every realization of this 25-vertex polytope does have a
Hamiltonian vertex tetrahedralization by the
[26-vertex theorem](README.md).

## A seven-edge example

For the least interior-edge count of a mesh of any simplicial polytope with a non-Hamiltonian boundary dual, the [four-edge theorem and its rank-two contact refinement](../factors/four-edges.md) give a lower bound of five. The [six-edge theorem](../factors/six-edges.md) raises the lower bound to **seven**, attained as follows. In McKay's file of order-42 non-Hamiltonian records with no triangular faces, take record 132 (numbering from one). In the polar simplicial type the deterministic face-walk labels give 23 vertices, of which vertex 7 has degree 15. Its cone therefore has exactly seven interior edges in every realization. The [four-clique cover search](edge-budget.md) rejects every budget-six choice for this type, so seven is its exact minimum over all vertex meshes. Enumerating complementary perfect matchings independently confirms that the boundary dual has no Hamiltonian cycle. Nevertheless the cone at vertex 4 has a 35-cell Hamiltonian path, with its full order given in the verifier. The minimum number of cells among *all* meshes is 27. We do not determine the minimum among Hamiltonian meshes here.

Run `python3 seven_edges.py nonham42m4.pc` with the [hash-pinned order-42 file](README.md#reproduce-the-calculation). The seven-edge example bounds the range of a sufficient boundary-cycle test. It supplies no upper limit on the interior-edge counts for which Hamiltonian tetrahedralizations might always exist. [Verifier](seven_edges.py)
