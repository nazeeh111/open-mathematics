# Vertex placing on the 84-vertex obstruction

The published integer realization of the 84-vertex type that defeats every pulling apex admits a **266-cell Hamiltonian placing tetrahedralization**. Start with four vertices and insert the others in the certified order, coning over the visible triangles at each insertion. The Hamiltonian path visits each newly added cap in one block, in insertion order. Every full-dimensional prefix therefore already has a Hamiltonian path. This addresses the vertex shelling approach for this particular realization. The open question concerns every convex polytope. [Certificate](cap-path.json) · [Coordinate fixture](../hard-instance/) · [Chin, Ding and Wang](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf)

The endpoint restriction matters even on this realization. For example, no chronological path from **any** placing order ends at a cell incident to boundary facet {0,1,64}. Also, a different [308-cell placing mesh](placing-path.json) admits a Hamiltonian path, while no placing order generating those cells admits a chronological one in either orientation.

## Searching across placing orders

Assume all vertices are extreme and no four are coplanar. For a subset S of at least four vertices and a boundary facet F of its hull, ask for a placing order on S whose Hamiltonian path visits caps chronologically and ends at the cell supporting F. At the first call the terminal facet may also be unspecified. Four vertices give the single-cell base case.

Try every possible last vertex x. If F is prescribed then x must belong to F. Indeed, every cell of the final cap contains x. Its face opposite x is a visible facet of the previous hull, and such a face is interior after insertion. Delete x and compute the triangles visible from x on the remaining hull. Their vertices are precisely the polygon corners in the central projection of that cap. The [visible-vertex argument](../degree4/low-degree.md) proves that these corners are exactly the neighbors of x before deletion. Thus it suffices to test triples of neighbors. A triangle is visible precisely when all remaining vertices off it lie strictly opposite x. General position makes these triangles independent of the earlier placing order.

Their edge-adjacency graph is the dual tree of a triangulated polygon. The cap can be the final block in a Hamiltonian path exactly when this tree is a path and the path can be entered at one end from the preceding mesh. If F is prescribed, its supporting cap cell must be the last one. For each allowed orientation, let E be the base triangle of the first cap cell. The required preceding state is exactly (S minus x, E). A successful predecessor extends by appending the cap path. Conversely every chronological path gives one of those predecessors. This proves completeness by induction, including single-cell caps. Failed states may be cached by subset and required facet since neither depends on the preceding mesh. The procedure decides this restricted construction in exponential worst-case subset space.

On the stored coordinates the search found the 266-cell certificate after exhausting 29 states. Its 81 stages include the initial cell and caps of up to nine cells. The integer mesh verifier checked 35,245 pairwise intersections, 265 face adjacencies, all 164 boundary facets, and equality of the total cell volume with the hull volume. For the forbidden terminal facet, the only candidates are 0, 1 and 64. The nine-cell cap at 0 has two degree-three nodes. The cap paths at 1 and 64 have respectively nine and five cells, and the required terminal cell has degree two in each. Thus no first deletion is possible in the reverse search. This rules out prescribed termination for this facet under chronological placing.

## A nine-vertex obstruction to prescribing the last facet

In the [nine-vertex integer example](rooted9.json), prescribe facet 012. Its plane supports all nine points and all 126 quadruple determinants are nonzero. Digits below denote vertex labels. If the last inserted vertex is 0, the visible triangles are the three-node path 167–126–256. At vertex 1 the path is 078–028–238. At vertex 2 it is 045–014–134. These lists follow by testing supporting triples after each deletion. In all three cases the cap cell containing 012 lies in the middle. It cannot finish a traversal of all three cells. These three deletions exhaust the candidates for a chronological path ending at 012, over all meshes and all placing orders. Thus induction with an arbitrary prescribed terminal facet fails even with no coplanar quadruples.

The same polytope does have a [placing mesh with a Hamiltonian path ending at 012](rooted9-path.json). Its 14 cells have sixfold volume 933. The verifier checks all 91 pairwise intersections. The same order 3,5,7,8,4,6,1,2,0 admits another, chronological path on those cells with a different final contact, as the free-end search verifies. This leaves the free-end existence question open.

## Searching the orders of a fixed mesh

For a given tetrahedralization keep a prospective base tetrahedron protected. In the current mesh, a vertex x outside that base can be removed if and only if, for every surviving tetrahedron xabc, all remaining vertices other than x are on the closed side of abc opposite x. Necessity follows because in a placing step abc is a strictly visible facet triangle of the older convex hull. For sufficiency, each open removed cell is outside that older hull and all surviving cells are inside. A dense set of interior points of the older hull avoids the finitely many cell faces and so must be in surviving cells. Closure gives coverage. The protected base ensures full dimension. The opposite triangles are precisely the visible triangulated boundary by uniqueness of the coning extension. [Cap uniqueness proof](../degree4/low-degree.md)

These tests remain true as further vertices are deleted. Each obstruction uses three face vertices and one vertex on the same open side as x. If a full deletion order exists with the given base, any currently removable vertex can be moved to the front, since earlier removals in the old order remain permissible after that move. Greedy removal for each candidate base is therefore exhaustive. The checker also replays any positive order. Related work treats recovery of general lexicographic triangulations from their volume vectors. [Lee and Weber](https://arxiv.org/abs/1711.06699)

For chronological recovery in a fixed mesh, use the same removability test. The cap consists of exactly the surviving cells containing x. Its induced dual must be a path with the specified terminal cell at one end, when that cell is prescribed. Pass the unique surviving neighbor across the opposite face of the entry cell as the terminal cell for the recursive call. This exhausts both orientations and every order for the mesh. It rejects the 308-cell mesh after 33 states. The earlier 157-cell cycle mesh, the 161-cell one-flip path mesh and the 313-cell search mesh each fail the unrestricted placing-order recovery test at these coordinates.

## Exact replay

Run in this directory with Python 3.10 or newer. The order search, fixed-mesh tests and geometry checks use the standard library.

```sh
python3 cap_order.py ../hard-instance/polytope.json --save replay-cap.json
cmp cap-path.json replay-cap.json
python3 cap_order.py ../hard-instance/polytope.json --end-facet 0 1 64
python3 placing.py ../hard-instance/polytope.json cap-path.json placing-path.json ../gluing/cycle.json ../factors/apex10.json path.json
python3 verify.py ../hard-instance/polytope.json cap-path.json
python3 verify.py ../hard-instance/polytope.json placing-path.json
python3 cap_order.py rooted9.json --end-facet 0 1 2
python3 cap_order.py rooted9.json
python3 placing.py rooted9.json rooted9-path.json
python3 verify.py rooted9.json rooted9-path.json
```

For the 308-cell witness, Python's seed-1 shuffle gives the order. Applying `Geometry.place` from [search.py](search.py) directly gives its cells. Z3 4.15.3.0 found the path; checking the stored certificate requires no solver. The exact verifier checks all 47,278 tetrahedron-pair intersections and 307 path adjacencies.

The [Lean audit](../lean/Placing84.lean) checks both 84-label permutations, both path lengths, label validity, distinctness, consecutive triangular adjacency and the chronological ordering of the 266-cell certificate in the kernel. Its separate executable integer replay reconstructs both sets of cells and both boundaries. The general geometry and the exhaustive negative order searches are outside the kernel proof.

Nazeeh Abdul-Hadi selected the mathematical target and specified the all-tetrahedralizations and verification requirements. OpenAI Codex developed and tested these recurrences, generated the placing orders and certified the paths. The witness construction concerns this realization and these vertex orders.
