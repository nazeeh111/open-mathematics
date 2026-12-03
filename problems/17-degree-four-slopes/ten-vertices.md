# Five slopes suffice through ten vertices

The subsequent [eleven-vertex proof](eleven-vertices.md) determines the minimum order as twelve.

**Every simple graph of maximum degree at most four on at most ten vertices admits a proper drawing with five slopes.** Every connected graph in this range except K₅ admits the single palette {∞,0,1,2,3}. The minimum order of a graph requiring six slopes is therefore **eleven or twelve**. Any eleven-vertex example must be connected.

The [order-nine catalogue and low-degree extension proof](nine-vertices.md) reduce order ten to connected graphs of minimum degree at least three. The following enumeration covers the remaining candidates, allowing each drawing to be restricted to a subgraph.

Add edges between nonadjacent vertices of degree below four until this is impossible. Connectivity and the minimum degree are preserved. All deficient vertices now have degree three and form a clique. Their number is even by the degree sum. Four would form an isolated complete component, so there are either two adjacent deficient vertices or none.

## Contracting an edge

For two adjacent degree-three vertices, contract their edge and retain just one copy of each resulting edge. With k common neighbors, k is 0, 1, or 2. The merged vertex x has degree 4−k. The k common neighbors have degree three and every other vertex has degree four. This connected nine-vertex graph is short of quartic degree by 2k incidences. Its maximal completion adds at most k edges.

For a quartic graph, if adjacent vertices have k≥2 common neighbors, contract in the same way. Here k is 2 or 3, x has degree 6−k, and the deficit is 2k−2. Again at most two edges can be added.

The replay starts with all maximal nine-vertex representatives and undoes up to two added edges. For every possible x it checks the indicated degree pattern. The degree-three vertices other than x must be exactly the common neighbors and adjacent to x. Keep the common neighbors at both new endpoints, distribute the remaining neighbors in every equal-size split, and restore the contracted edge.

## Splitting at a quartic vertex

If every adjacent pair has at most one common neighbor, the graph induced by the four neighbors of any vertex v has maximum degree one. Partition them into two pairs, each a nonedge. Delete v and add the two edges. This gives a simple quartic graph on nine vertices, necessarily connected because every simple quartic component has at least five vertices. To reverse the operation the replay tries every pair of disjoint edges in every quartic nine-vertex representative.

The [enumerator](palette/ten_candidates.py) removes isomorphic outputs by checking adjacency under bijections. The result has 59 connected quartic graphs and 200 maximal connected graphs with two degree-three vertices. The quartic count agrees with the [House of Graphs catalogue](https://houseofgraphs.org/meta-directory/quartic). The two reductions were independently reviewed.


## Checking the drawings

From the problem folder run `python3 palette/ten_candidates.py` with assertions enabled. It reconstructs all 259 graphs and tests each integer-coordinate drawing in the [certificate](palette/ten-points.jsonl). Every edge is vertical or has slope 0, 1, 2 or 3. Each nonincident point on an edge line has positive dot product between the displacement vectors from its two endpoints, placing it outside the closed segment. Vertex positions are pairwise distinct. The replay needs only the Python standard library.

Together with the low-degree extension proof this covers every connected input of order ten. Disconnected inputs without a K₅ component can share the rational palette by translating components apart. If K₅ occurs, the other at most five vertices fit into a separate pentagon. An eleven-vertex disconnected input has components of order at most ten; without K₅ they again share the rational palette. Alongside K₅ at most six vertices remain and these share its pentagon palette by the previous order-six replay. The twelve-vertex lower-bound example is linked from the problem index.

Nazeeh Abdul-Hadi selected the question and drawing rules and requested exact verification. Codex developed and reviewed the reductions and found coordinates using grid search, integer lattice backtracking and Z3. The finite theorem is verified in Python. Its enumeration has no Lean completeness proof here. The absolute-bound question remains open.
